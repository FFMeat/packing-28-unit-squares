import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! An isolated algebraic root, independent of the packing computation. -/
noncomputable section
namespace Sq28

def poly (x : ℝ) : ℝ :=
  x^6 + 8*x^5 - 13*x^4 - 4*x^3 + 3*x^2 - 4*x + 1

def lower : ℝ := 270676649841245503488126 / 10^24
def upper : ℝ := 270676649841245503488127 / 10^24

def side (x : ℝ) : ℝ := (7 + 6*x - x^2) / (1 + 2*x - x^2)

theorem root_exists : ∃ x : ℝ, (lower ≤ x ∧ x ≤ upper) ∧ poly x = 0 := by
  have hcont : Continuous poly := by unfold poly; fun_prop
  have h : (0 : ℝ) ∈ Set.Icc (poly upper) (poly lower) := by
    constructor <;> norm_num [poly, lower, upper]
  exact intermediate_value_Icc' (show lower ≤ upper by norm_num [lower, upper])
    hcont.continuousOn h

private def f (x : ℝ) : ℝ := x^3 + 8*x^2 - 13*x - 4

private theorem f_decreasing {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 3/10) :
    f y < f x := by
  have hx' : x ≤ 3/10 := by linarith
  have hy' : 0 ≤ y := by linarith
  have h : x^2 + x*y + y^2 + 8*(x+y) - 13 < 0 := by
    nlinarith [mul_le_mul_of_nonneg_right hx' hx, mul_le_mul_of_nonneg_right hy hx,
      mul_le_mul_of_nonneg_right hy hy']
  have neg := mul_neg_of_pos_of_neg (sub_pos.mpr hxy) h
  unfold f
  linarith only [neg]

theorem poly_decreasing {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ 3/10) :
    poly y < poly x := by
  have h := f_decreasing hx.le hxy hy
  have hx' : f x < 0 := by
    have h₀ := f_decreasing (le_refl 0) hx (hxy.le.trans hy)
    exact h₀.trans (by norm_num [f])
  have ha := mul_lt_mul_of_pos_right h (pow_pos (hx.trans hxy) 3)
  have hb := mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hx.le hxy.le 3) hx'.le
  have hc := mul_neg_of_pos_of_neg (sub_pos.mpr hxy) (show 3*(y+x)-4 < 0 by linarith)
  unfold poly
  unfold f at ha hb
  linarith only [ha, hb, hc]

noncomputable def t : ℝ := Classical.choose root_exists

theorem t_bounds : lower ≤ t ∧ t ≤ upper := (Classical.choose_spec root_exists).1
theorem poly_t : poly t = 0 := (Classical.choose_spec root_exists).2

theorem t_coarse : 27/100 < t ∧ t < 28/100 := by
  have h := t_bounds
  unfold lower upper at h
  constructor <;> linarith

theorem root_unique {x : ℝ} (hx : 27/100 < x) (hy : x < 28/100) (hz : poly x = 0) :
    x = t := by
  obtain ⟨a,b⟩ := t_coarse
  rcases lt_trichotomy x t with h|h|h
  · have hh := poly_decreasing (by linarith : 0 < x) h (by linarith)
    linarith [poly_t]
  · exact h
  · have hh := poly_decreasing (by linarith : 0 < t) h (by linarith)
    linarith [poly_t]

theorem den_pos : 0 < 1 + 2*t - t^2 := by
  obtain ⟨a,b⟩ := t_coarse
  nlinarith

theorem side_bounds :
    58244446166740592969586 / 10^22 < side t ∧ side t < 58244446166740592969587 / 10^22 := by
  obtain ⟨a,b⟩ := t_bounds
  have u : 0 ≤ lower := by norm_num [lower]
  have v : 0 ≤ t := u.trans a
  have aa := pow_le_pow_left₀ u a 2
  have bb := pow_le_pow_left₀ v b 2
  unfold lower at a aa
  unfold upper at b bb
  unfold side
  rw [lt_div_iff₀ den_pos, div_lt_iff₀ den_pos]
  constructor <;> linarith only [a,b,aa,bb]

end Sq28
