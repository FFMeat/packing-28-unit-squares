import Sq28.Discrete
import Sq28.Fixed

/-! Magnitude bounds and exact signed 64-bit calculations. -/
namespace Sq28.Discrete

def Mag (r x : ℤ) : Prop := -r ≤ x ∧ x ≤ r

theorem Mag.weaken {r s x : ℤ} (h : Mag r x) (hs : r ≤ s) : Mag s x :=
  ⟨le_trans (neg_le_neg hs) h.1, le_trans h.2 hs⟩

theorem Mag.add {r s x y : ℤ} (h : Mag r x) (g : Mag s y) : Mag (r+s) (x+y) := by
  unfold Mag at *
  omega

theorem Mag.sub {r s x y : ℤ} (h : Mag r x) (g : Mag s y) : Mag (r+s) (x-y) := by
  unfold Mag at *
  omega

theorem Mag.mul {r s x y : ℤ} (h : Mag r x) (g : Mag s y) : Mag (r*s) (x*y) := by
  apply abs_le.mp
  rw [abs_mul]
  exact mul_le_mul (abs_le.mpr h) (abs_le.mpr g) (abs_nonneg _) ((abs_nonneg _).trans (abs_le.mpr h))

theorem Mag.exact {r x : ℤ} (h : Mag r x) (hr : r < 9223372036854775808) :
    x.bmod (2^64) = x := by
  unfold Mag at h
  apply Int.bmod_eq_of_le <;> norm_num <;> omega

theorem small_spec (p : P) :
    small p = true ↔ Mag 16777216 p.x.toInt ∧ Mag 16777216 p.y.toInt := by
  simp only [small, within, Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le]
  rfl

theorem normal_spec (d : P) :
    normal d = true ↔ Mag 268435456 d.x.toInt ∧ Mag 268435456 d.y.toInt := by
  simp only [normal, within, Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le]
  rfl

theorem good_spec (h : Wall) :
    good h = true ↔ normal h.d = true ∧ Mag 36028797018963968 h.t.toInt := by
  simp only [good, within, Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le]
  rfl

theorem prod_mag {d p : P} (hd : normal d = true) (hp : small p = true) :
    Mag 9007199254740992 (ip d.z p.z) := by
  obtain ⟨hx,hy⟩ := (normal_spec _).mp hd
  obtain ⟨hu,hv⟩ := (small_spec _).mp hp
  exact (hx.mul hu).add (hy.mul hv)

theorem prod_exact {d p : P} (hd : normal d = true) (hp : small p = true) :
    (prod d p).toInt = ip d.z p.z := by
  simp only [prod, Int64.toInt_add, Int64.toInt_mul, Int.bmod_add_bmod, Int.add_bmod_bmod]
  exact (prod_mag hd hp).exact (by decide)

theorem cr_mag {d e : P} (hd : normal d = true) (he : normal e = true) :
    Mag 144115188075855872 (det d.z e.z) := by
  obtain ⟨hx,hy⟩ := (normal_spec _).mp hd
  obtain ⟨hu,hv⟩ := (normal_spec _).mp he
  exact (hx.mul hv).sub (hy.mul hu)

theorem cr_exact {d e : P} (hd : normal d = true) (he : normal e = true) :
    (cr d e).toInt = det d.z e.z := by
  simp only [cr, Int64.toInt_sub, Int64.toInt_mul, Int.bmod_sub_bmod, Int.sub_bmod_bmod]
  exact (cr_mag hd he).exact (by decide)

theorem orient_exact {a b c : P} (ha : small a = true) (hb : small b = true)
    (hc : small c = true) :
    (orient a b c).toInt = det (a.z - c.z) (b.z - c.z) := by
  obtain ⟨hx,hy⟩ := (small_spec _).mp ha
  obtain ⟨hu,hv⟩ := (small_spec _).mp hb
  obtain ⟨hr,hs⟩ := (small_spec _).mp hc
  simp only [orient, Int64.toInt_sub, Int64.toInt_mul, Int.bmod_sub_bmod,
    Int.sub_bmod_bmod, Int.bmod_mul_bmod, Int.mul_bmod_bmod]
  exact (((hx.sub hr).mul (hv.sub hs)).sub ((hy.sub hs).mul (hu.sub hr))).exact (by decide)

theorem hi30_exact (a : Int64) : (hi30 a).toInt = a.toInt / 1073741824 := by
  rw [hi30, ← Int64.toInt_toBitVec, Int64.toBitVec_shiftRight,
    BitVec.toInt_sshiftRight', Int64.toInt_toBitVec, Int.shiftRight_eq_div_pow]
  rfl

theorem shr21_exact (a : Int64) : (a >>> 21).toInt = a.toInt / 2097152 := by
  rw [← Int64.toInt_toBitVec, Int64.toBitVec_shiftRight,
    BitVec.toInt_sshiftRight', Int64.toInt_toBitVec, Int.shiftRight_eq_div_pow]
  rfl

end Sq28.Discrete
