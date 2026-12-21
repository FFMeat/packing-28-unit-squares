import Sq28.Parameters

/-! An integer filter for signs of linear forms at the exact algebraic root.
It uses the proven bounds in `frame_bounds` and keeps exact cancellations. -/
namespace Sq28

structure Lin where
  k : ℤ
  a : ℤ
  x : ℤ
  y : ℤ
  d : ℤ
  r : ℤ
  deriving Repr, DecidableEq

namespace Lin

instance instAdd : Add Lin where
  add u v := ⟨u.k+v.k,u.a+v.a,u.x+v.x,u.y+v.y,u.d+v.d,u.r+v.r⟩
instance instNeg : Neg Lin where
  neg u := ⟨-u.k,-u.a,-u.x,-u.y,-u.d,-u.r⟩
instance instSub : Sub Lin where
  sub u v := u + -v
instance instSmul : SMul ℤ Lin where
  smul z u := ⟨z*u.k,z*u.a,z*u.x,z*u.y,z*u.d,z*u.r⟩

def const (z : ℤ) : Lin := ⟨z,0,0,0,0,0⟩
def span : Lin := ⟨0,0,1,1,0,0⟩
def length : Lin := ⟨2,2,0,0,0,0⟩

noncomputable def val (u : Lin) : ℝ := u.k + u.a*A + u.x*c + u.y*s + u.d*drift + u.r*shift

@[simp] theorem val_add (u v : Lin) : (u+v).val = u.val + v.val := by
  change val ⟨u.k+v.k,u.a+v.a,u.x+v.x,u.y+v.y,u.d+v.d,u.r+v.r⟩ = _
  simp [val]; ring
@[simp] theorem val_neg (u : Lin) : (-u).val = -u.val := by
  change val ⟨-u.k,-u.a,-u.x,-u.y,-u.d,-u.r⟩ = _
  simp [val]; ring
@[simp] theorem val_sub (u v : Lin) : (u-v).val = u.val - v.val := by
  change (u + -v).val = _
  rw [val_add,val_neg,sub_eq_add_neg]
@[simp] theorem val_zsmul (z : ℤ) (u : Lin) : (z • u).val = z * u.val := by
  simp [val, HSMul.hSMul, SMul.smul]; ring

@[simp] theorem val_const (z : ℤ) : (const z).val = z := by simp [val,const]
@[simp] theorem val_span : span.val = c+s := by simp [span,val]
@[simp] theorem val_length : length.val = side t := by simp [length,val,A]; ring

def contrib (k n : ℤ) : ℤ := min (k*n) (k*(n+1))

def lb (u : Lin) : ℤ := u.k*10^16 +
  contrib u.a 19122223083370296 + contrib u.x 8634712008151669 +
  contrib u.y 5043981417122922 + contrib u.d (-6866275139393378) +
  contrib u.r 1522057352486758

private theorem contrib_lb (k n : ℤ) (v : ℝ)
    (h : n ≤ 10^16 * v ∧ 10^16 * v ≤ (n:ℝ)+1) :
    (contrib k n : ℝ) ≤ 10^16 * (k * v) := by
  by_cases hk : (0:ℝ) ≤ k
  · have hm : (contrib k n : ℝ) ≤ ((k*n:ℤ):ℝ) := by
      exact_mod_cast (min_le_left (k*n) (k*(n+1)))
    rw [Int.cast_mul] at hm
    linarith only [mul_le_mul_of_nonneg_left h.1 hk,hm]
  · have hm : (contrib k n : ℝ) ≤ ((k*(n+1):ℤ):ℝ) := by
      exact_mod_cast (min_le_right (k*n) (k*(n+1)))
    rw [Int.cast_mul,Int.cast_add,Int.cast_one] at hm
    linarith only [mul_le_mul_of_nonpos_left h.2 (le_of_not_ge hk),hm]

theorem lb_sound (u : Lin) : (lb u : ℝ) ≤ 10^16 * u.val := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := frame_bounds
  norm_num at h₁ h₂ h₃ h₄ h₅
  have a := contrib_lb u.a 19122223083370296 A (by norm_num; exact h₁)
  have x := contrib_lb u.x 8634712008151669 c (by norm_num; exact h₂)
  have y := contrib_lb u.y 5043981417122922 s (by norm_num; exact h₃)
  have d := contrib_lb u.d (-6866275139393378) drift (by norm_num; exact h₄)
  have r := contrib_lb u.r 1522057352486758 shift (by norm_num; exact h₅)
  unfold lb val
  push_cast
  linarith only [a,x,y,d,r]

def ok (u : Lin) : Bool := decide (0 ≤ u.lb)

theorem sound {u : Lin} (h : u.ok = true) : 0 ≤ u.val := by
  have h₁ : (0:ℤ) ≤ u.lb := of_decide_eq_true h
  have h₂ : (0:ℝ) ≤ u.lb := by exact_mod_cast h₁
  linarith only [h₂,lb_sound u]

def absOK (r v : Lin) : Bool := (r-v).ok && (r+v).ok
def far (r v : Lin) : Bool := (v-r).ok || (-v-r).ok

theorem abs_sound {r v : Lin} (h : absOK r v = true) : |v.val| ≤ r.val := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  have ha := sound a
  have hb := sound b
  rw [val_sub] at ha
  rw [val_add] at hb
  rw [abs_le]
  constructor <;> linarith

theorem far_sound {r v : Lin} (h : far r v = true) : r.val ≤ |v.val| := by
  rw [le_abs]
  rcases Bool.or_eq_true_iff.mp h with h|h
  · have ha := sound h
    rw [val_sub] at ha
    left; linarith
  · have ha := sound h
    rw [val_sub,val_neg] at ha
    right; linarith

end Lin
end Sq28
