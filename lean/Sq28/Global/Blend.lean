import Sq28.Global.Direction

/-! A rational substitute for the angular bisector estimate. The excess
of the sum of the barycentric coefficients over 1 is exactly
2(x-l)(r-x) / ((1+l*r)(1+x²)). All endpoints are included. -/
noncomputable section
namespace Sq28.Global

structure Blend (u v w : V) (γ : ℝ) where
  a : ℝ
  b : ℝ
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  lo : 1 ≤ a+b
  hi : γ*(a+b) ≤ 1
  eq : u = a • v + b • w

def discount (l r : ℝ) := 1 - (r-l)^2/2

theorem interpolate {l x r : ℝ} (hl : 0 ≤ l) (hlx : l ≤ x)
    (hxr : x ≤ r) (hlr : l < r) :
    Nonempty (Blend (dir x) (dir l) (dir r) (discount l r)) := by
  have hx : 0 ≤ x := hl.trans hlx
  have hr : 0 ≤ r := hx.trans hxr
  have h : 0 < r-l := sub_pos.mpr hlr
  have hp : 0 ≤ r-x := sub_nonneg.mpr hxr
  have hq : 0 ≤ x-l := sub_nonneg.mpr hlx
  let a := ((r-x)*(1+x*r)*(1+l^2))/((r-l)*(1+l*r)*(1+x^2))
  let b := ((x-l)*(1+l*x)*(1+r^2))/((r-l)*(1+l*r)*(1+x^2))
  have sum : a+b = 1 + 2*(x-l)*(r-x)/((1+l*r)*(1+x^2)) := by
    unfold a b
    field_simp
    ring
  have low : 1 ≤ a+b := by
    rw [sum]
    exact le_add_of_nonneg_right (by positivity)
  have high : a+b ≤ 1+(r-l)^2/2 := by
    rw [sum]
    apply add_le_add_right
    have den : 1 ≤ (1+l*r)*(1+x^2) := by
      exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
        (le_add_of_nonneg_right (sq_nonneg x))
    exact (div_le_self (by positivity) den).trans (by nlinarith only [sq_nonneg (2*x-l-r)])
  refine ⟨a,b,by unfold a; positivity,by unfold b; positivity,low,?_,?_⟩
  · unfold discount
    nlinarith only [high,mul_le_mul_of_nonneg_left low (sq_nonneg (r-l))]
  · ext <;> simp only [a,b,dir,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul] <;> field_simp <;> ring

namespace Blend
variable {u v w : V} {γ : ℝ} (h : Blend u v w γ)

theorem proj (z : V) : dot u z = h.a * dot v z + h.b * dot w z := by
  exact (congrArg (fun y => dot y z) h.eq).trans (by simp)

theorem positive : 0 < h.a ∨ 0 < h.b := by
  by_contra! e
  linarith only [e.1,e.2,h.lo]

theorem strict {x y X Y : ℝ} (hx : x < X) (hy : y < Y) :
    h.a*x+h.b*y < h.a*X+h.b*Y := by
  rcases h.positive with hp|hp
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx hp)
      (mul_le_mul_of_nonneg_left hy.le h.b0)
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx.le h.a0)
      (mul_lt_mul_of_pos_left hy hp)

theorem either {x y X Y : ℝ} (hp : h.a*X+h.b*Y ≤ h.a*x+h.b*y) :
    X ≤ x ∨ Y ≤ y := by
  by_contra! e
  exact not_lt_of_ge hp (h.strict e.1 e.2)

theorem min_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min x y ≤ h.a*x+h.b*y := by
  calc
    _ ≤ (h.a+h.b)*min x y := le_mul_of_one_le_left (le_min hx hy) h.lo
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) h.a0)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) h.b0)

end Blend
end Sq28.Global
