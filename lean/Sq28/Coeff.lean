import Sq28.ContactData

/-! A vector of three integer linear forms represents twice the coefficients
of a signed row for the two translations and the relative sine. -/
namespace Sq28

namespace Lin
def radius (v : Lin) : ℤ := max (-v.lb) (-(-v).lb)

theorem radius_bound (v : Lin) : 10^16 * |v.val| ≤ (v.radius : ℝ) := by
  have h₁ : (-v.lb : ℤ) ≤ v.radius := le_max_left _ _
  have h₂ : (-(-v).lb : ℤ) ≤ v.radius := le_max_right _ _
  have hl : - (v.lb : ℝ) ≤ v.radius := by exact_mod_cast h₁
  have hr : - ((-v).lb : ℝ) ≤ v.radius := by exact_mod_cast h₂
  have hlo := lb_sound v
  have hhi := lb_sound (-v)
  rw [val_neg] at hhi
  rcases le_total 0 v.val with h|h
  · rw [abs_of_nonneg h]; linarith only [hr,hhi]
  · rw [abs_of_nonpos h]; linarith only [hl,hlo]
end Lin

structure Coeff where
  x : Lin
  y : Lin
  w : Lin
  deriving Repr

namespace Coeff

def zero : Coeff := ⟨Lin.const 0, Lin.const 0, Lin.const 0⟩
def add (u v : Coeff) : Coeff := ⟨u.x+v.x,u.y+v.y,u.w+v.w⟩
def mul (j : ℤ) (u : Coeff) : Coeff := ⟨j • u.x,j • u.y,j • u.w⟩
def radius (u : Coeff) : ℤ := u.x.radius+u.y.radius+u.w.radius
noncomputable def value (u : Coeff) (p a : Tile) : ℝ :=
  (u.x.val * (displacement p a).1 + u.y.val * (displacement p a).2 +
    u.w.val * sine p a)/2

@[simp] theorem zero_val (p a : Tile) : zero.value p a = 0 := by simp [value,zero]

@[simp] theorem add_val (u v : Coeff) (p a : Tile) :
    (add u v).value p a = u.value p a + v.value p a := by
  simp [add,value]
  ring

@[simp] theorem mul_val (j : ℤ) (u : Coeff) (p a : Tile) :
    (mul j u).value p a = j * u.value p a := by
  simp [mul,value]
  ring

private theorem bound_one {h z : ℝ} (v : Lin) (hz : |z| ≤ h) :
    10^16 * (v.val*z) ≤ (v.radius : ℝ)*h := by
  have h₀ : 0 ≤ h := (abs_nonneg z).trans hz
  have h₁ := mul_le_mul_of_nonneg_right (v.radius_bound) h₀
  have h₂ := mul_le_mul_of_nonneg_left hz (abs_nonneg v.val)
  have h₃ := le_abs_self (v.val*z)
  rw [abs_mul] at h₃
  linarith only [h₁,h₂,h₃]

theorem bound (u : Coeff) {p a : Tile} {h : ℝ} (hp : Close h p a) :
    2*10^16 * u.value p a ≤ u.radius * h := by
  unfold value radius
  push_cast
  linarith only [bound_one u.x hp.dx,bound_one u.y hp.dy,bound_one u.w hp.si]

end Coeff

namespace Dir

/-- Doubled projections of the horizontal unit vector. -/
def xUnit : Design :=
  ⟨Lin.const 2, Lin.const 0, ⟨0,0,2,0,0,0⟩, ⟨0,0,0,-2,0,0⟩, false⟩

theorem xUnit_ok : xUnit.coherent := by
  simp [Design.coherent,xUnit,Design.tile,Lin.val,Lin.const,e,J,dot]

theorem proj_x (n : Dir) : (n.proj xUnit).val = 2*n.vec.1 := by
  rw [projection xUnit_ok]
  have hz : xUnit.tile.z = ex := by norm_num [Design.tile,xUnit,Lin.val,Lin.const,ex]
  rw [hz,dot_comm,ex_dot]

theorem proj_y (n : Dir) : (n.proj xUnit.turn).val = 2*n.vec.2 := by
  rw [projection (Design.turn_ok _ xUnit_ok)]
  have hz : xUnit.turn.tile.z = ey := by
    rw [Design.turn_point]
    norm_num [Design.tile,xUnit,Lin.val,Lin.const,ey,J]
  rw [hz,dot_comm,ey_dot]

def coef (n : Dir) (x p : Design) : Coeff :=
  ⟨n.proj xUnit,n.proj xUnit.turn,n.turn.proj p - n.turn.proj x⟩

theorem coef_ok (n : Dir) {p x : Design} (hp : p.coherent) (hx : x.coherent) (a : Tile) :
    (n.coef x p).value p.tile a = linPt p.tile a x.tile.z n.vec := by
  unfold coef Coeff.value linPt
  simp only [proj_x,proj_y,Lin.val_sub,projection hp,projection hx,turn_vec,dot_J]
  have h : n.vec.1*(displacement p.tile a).1 + n.vec.2*(displacement p.tile a).2 =
      dot n.vec (displacement p.tile a) := rfl
  rw [J_sub,dot_sub]
  linarith only [h]

end Dir
end Sq28
