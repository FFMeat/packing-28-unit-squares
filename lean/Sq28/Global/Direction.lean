import Sq28.Plane
import Mathlib.Tactic.FieldSimp

/-! Exact half-angle coordinates and a maximum-norm perturbation estimate. -/

noncomputable section
namespace Sq28.Global

def first (u : V) : Prop := 0 ≤ u.1 ∧ 0 ≤ u.2

def dir (x : ℝ) : V := ((1 - x^2)/(1+x^2), 2*x/(1+x^2))

theorem dir_unit (x : ℝ) : dot (dir x) (dir x) = 1 := by
  simp only [dir,dot]
  field_simp
  ring

theorem dir_first {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : first (dir x) := by
  have h : 0 ≤ 1 - x^2 := by nlinarith
  unfold first dir
  exact ⟨div_nonneg h (by positivity), by dsimp; positivity⟩

theorem first_param {u : V} (hu : dot u u = 1) (h : first u) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ u = dir x := by
  obtain ⟨ha,hb⟩ := h
  have hp : 0 < 1 + u.1 := by linarith
  have hsq : u.1^2 + u.2^2 = 1 := by unfold dot at hu; nlinarith
  have hle : u.2 ≤ 1 := by nlinarith [sq_nonneg u.1]
  refine ⟨u.2/(1+u.1), div_nonneg hb hp.le, (div_le_iff₀ hp).mpr (by linarith), ?_⟩
  ext
  · simp only [dir]
    rw [eq_div_iff (by positivity)]
    field_simp
    linear_combination (1+u.1) * hsq
  · simp only [dir]
    rw [eq_div_iff (by positivity)]
    field_simp
    linear_combination u.2 * hsq

theorem dir_dist (x y : ℝ) :
    dot (dir x - dir y) (dir x - dir y) * ((1+x^2)*(1+y^2)) = (2*(x-y))^2 := by
  simp only [dir,dot,Prod.fst_sub,Prod.snd_sub]
  field_simp
  ring

theorem chord_bound {x y δ : ℝ} (h : |2*(x-y)| ≤ δ) :
    dot (dir x - dir y) (dir x - dir y) ≤ δ^2 := by
  have hden : 1 ≤ (1+x^2)*(1+y^2) := by
    nlinarith [sq_nonneg x,sq_nonneg y,mul_nonneg (sq_nonneg x) (sq_nonneg y)]
  have hnum : (2*(x-y))^2 ≤ δ^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have hn : 0 ≤ dot (dir x - dir y) (dir x - dir y) := by
    unfold dot
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  calc
    _ ≤ _ * ((1+x^2)*(1+y^2)) := le_mul_of_one_le_right hn hden
    _ = _ := dir_dist x y
    _ ≤ _ := hnum

theorem proj_bound {u v : V} {δ : ℝ} (hu : dot u u = 1)
    (hd : 0 ≤ δ) (hv : dot v v ≤ δ^2) : |dot u v| ≤ δ := by
  have h := dot_expand hu v v
  by_contra! hlt
  have sq := pow_lt_pow_left₀ hlt hd (by decide : (2 : ℕ) ≠ 0)
  rw [sq_abs] at sq
  nlinarith only [h, sq, hv, sq_nonneg (dot (J u) v)]

theorem sum_lower {u : V} (hu : dot u u = 1) (hf : first u) : 1 ≤ u.1 + u.2 := by
  unfold dot at hu
  nlinarith only [hu,hf.1,hf.2,mul_nonneg hf.1 hf.2]

theorem sum_close {u v : V} {δ : ℝ} (hd : 0 ≤ δ)
    (h : dot (u-v) (u-v) ≤ δ^2) : v.1 + v.2 - 2*δ ≤ u.1 + u.2 := by
  have x := (abs_le.mp (proj_bound (u := ex) (by simp [ex,dot]) hd h)).1
  have y := (abs_le.mp (proj_bound (u := ey) (by simp [ey,dot]) hd h)).1
  simp only [ex_dot,ey_dot,Prod.fst_sub,Prod.snd_sub] at x y
  linarith only [x,y]

def InBox (u z : V) (r : ℝ) : Prop := |dot u z| ≤ r ∧ |dot (J u) z| ≤ r

theorem change_frame {u v z : V} {δ r : ℝ} (hu : dot u u = 1) (hv : dot v v = 1)
    (hd : 0 ≤ δ) (h : dot (u-v) (u-v) ≤ δ^2)
    (hz : InBox v z r) : InBox u z ((1+δ)*r) := by
  have hcos : |dot v u| ≤ 1 := proj_bound hv zero_le_one (by simp [hu])
  have hsin := proj_bound (u := J v) (by simpa only [dot_JJ] using hv) hd h
  rw [dot_sub,dot_J_left,sub_zero] at hsin
  constructor
  · rw [dot_expand hv]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,add_mul]
    exact add_le_add (mul_le_mul hcos hz.1 (abs_nonneg _) zero_le_one)
      (mul_le_mul hsin hz.2 (abs_nonneg _) hd)
  · rw [dot_expand hv,dot_JJ]
    rw [dot_J v u,abs_neg] at hsin
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, add_mul, add_comm (1*r)]
    exact add_le_add (mul_le_mul hsin hz.1 (abs_nonneg _) hd)
      (mul_le_mul hcos hz.2 (abs_nonneg _) zero_le_one)

end Sq28.Global
