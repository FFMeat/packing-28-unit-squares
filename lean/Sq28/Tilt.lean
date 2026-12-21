import Sq28.Stability
import Sq28.Original
import Mathlib.Analysis.Real.Pi.Bounds

/-! Intrinsic tilt in radians, independent of all choices of frame. -/
noncomputable section
namespace Sq28
open Real

def inclination (u : V) : ℝ := arcsin (min |u.1| |u.2|)
def tilt (θ : ℝ) : ℝ := inclination (Original.axis θ)
def degrees (x : ℝ) := 180*x/π

theorem inclination_axis {u v : V} (h : Axis u v) : inclination v = inclination u := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [inclination,J,min_comm]

theorem inclination_mirror (k : Global.Sym) (u : V) :
    inclination (Global.mirror k u) = inclination u := by
  fin_cases k <;> simp [inclination,Global.mirror]

theorem tilt_periodic : Function.Periodic tilt (π/2) := by
  intro x
  simp only [tilt,inclination,Original.axis,cos_add_pi_div_two,sin_add_pi_div_two,abs_neg,min_comm]

theorem tilt_even (x : ℝ) : tilt (-x) = tilt x := by
  simp [tilt,inclination,Original.axis]

theorem tilt_quarter {x : ℝ} (h : |x| ≤ π/4) : tilt x = |x| := by
  have aux {y : ℝ} (hn : 0 ≤ y) (hu : y ≤ π/4) : tilt y = y := by
    have half : y ≤ π/2 := by linarith
    have sl : sin y ≤ cos y := by
      rw [← sin_pi_div_two_sub]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have sp := sin_nonneg_of_nonneg_of_le_pi hn (by linarith)
    simp only [tilt,inclination,Original.axis,abs_of_nonneg sp,abs_of_nonneg (sp.trans sl),
      min_eq_right sl,arcsin_sin (by linarith : -(π/2) ≤ y) half]
  have a := aux (abs_nonneg _) h
  rcases le_total 0 x with hn|hn
  · exact (congrArg tilt (abs_of_nonneg hn).symm).trans a
  · rw [← tilt_even x]
    exact (congrArg tilt (abs_of_nonpos hn).symm).trans a

/-- This gives a nearest multiple and handles equal distances at π/4. -/
theorem tilt_nearest (θ : ℝ) :
    ∃ n : ℤ, tilt θ = |θ - n*(π/2)| ∧ ∀ m : ℤ, tilt θ ≤ |θ - m*(π/2)| := by
  let n := ⌊θ/(π/2)+1/2⌋
  have hn : (n:ℝ) - 1/2 ≤ θ/(π/2) := by
    unfold n
    linarith only [Int.floor_le (θ/(π/2)+1/2)]
  have hu : θ/(π/2) ≤ (n:ℝ) + 1/2 := by
    unfold n
    linarith only [Int.lt_floor_add_one (θ/(π/2)+1/2)]
  have hd : |θ - n*(π/2)| ≤ π/4 := by
    rw [abs_le]
    constructor <;> linarith only [(le_div_iff₀ pi_div_two_pos).mp hn,
      (div_le_iff₀ pi_div_two_pos).mp hu]
  have eq : tilt θ = |θ - n*(π/2)| := by
    rw [← tilt_quarter hd,tilt_periodic.sub_int_mul_eq]
  refine ⟨n,eq,fun m => ?_⟩
  rcases le_total |θ - m*(π/2)| (π/4) with h|h
  · rw [← tilt_quarter h,tilt_periodic.sub_int_mul_eq]
  · exact eq.le.trans (hd.trans h)

def designAngle := arcsin s

theorem designAngle_eq : cos designAngle = c ∧ sin designAngle = s := by
  unfold designAngle
  constructor
  · rw [cos_arcsin,show 1-s^2 = c^2 by linarith only [cs_unit],Real.sqrt_sq_eq_abs,
      abs_of_pos c_pos]
  · exact sin_arcsin (by linarith only [s_pos]) (by linarith only [frame_bounds.2.2.1.2])

theorem design_angle_bounds :
    302913/10000 < degrees designAngle ∧ degrees designAngle < 302915/10000 := by
  let δ := designAngle - π/6
  obtain ⟨_,⟨cl,cu⟩,⟨sl,su⟩,_⟩ := frame_bounds
  have hl : 1732050/10^6 ≤ √3 := by
    nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),Real.sqrt_nonneg 3]
  have hu : √3 ≤ 1732051/10^6 := by
    nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),Real.sqrt_nonneg 3]
  have ss : sin δ = s * (√3/2) - c/2 := by
    unfold δ
    rw [sin_sub,designAngle_eq.1,designAngle_eq.2,cos_pi_div_six,sin_pi_div_six]
    ring
  have cc : cos δ = c * (√3/2) + s/2 := by
    unfold δ
    rw [cos_sub,designAngle_eq.1,designAngle_eq.2,cos_pi_div_six,sin_pi_div_six]
    ring
  have sil : 50857/10^7 ≤ sin δ := by
    linarith only [ss,sl,cu,mul_le_mul_of_nonneg_left hl s_pos.le]
  have siu : sin δ ≤ 50861/10^7 := by
    linarith only [ss,su,cl,mul_le_mul_of_nonneg_left hu s_pos.le]
  have col : 99998/10^5 ≤ cos δ := by
    linarith only [cc,cl,sl,mul_le_mul_of_nonneg_left hl c_pos.le]
  have cp : 0 < cos δ := by linarith only [col]
  have dn : 0 ≤ δ := by
    apply sub_nonneg.mpr
    apply (le_arcsin_iff_sin_le (x := π/6) (y := s)
      ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
      ⟨by linarith only [s_pos],by linarith only [su]⟩).mpr
    rw [sin_pi_div_six]
    linarith only [sl]
  have du : δ < π/2 := by
    unfold δ designAngle
    linarith only [arcsin_le_pi_div_two s,pi_pos]
  have dl := sin_le dn
  have dt := le_tan dn du
  rw [tan_eq_sin_div_cos,le_div_iff₀ cp] at dt
  have bound : δ ≤ 50863/10^7 := by
    linarith only [siu,dt,mul_le_mul_of_nonneg_left col dn]
  unfold δ at sil dl bound
  unfold degrees
  rw [lt_div_iff₀ pi_pos,div_lt_iff₀ pi_pos]
  constructor <;> linarith only [pi_gt_d4,pi_lt_d4,sil,dl,bound]

end Sq28
