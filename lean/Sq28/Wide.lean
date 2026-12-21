import Sq28.Arithmetic

/-! Exact comparison of triple products with signs. The carried low
part determines the comparison even at equality. -/
namespace Sq28.Discrete

theorem lo30_exact (a : Int64) :
    (lo30 a).toInt = a.toInt - (hi30 a).toInt * 1073741824 := by
  simp only [lo30, Int64.toInt_sub, Int64.toInt_mul, Int.sub_bmod_bmod]
  change (a.toInt - (hi30 a).toInt * 1073741824).bmod (2^64) = _
  rw [hi30_exact]
  apply Int.bmod_eq_of_le <;> norm_num <;> omega

def DigitOK (a : Int64) := Mag 288230376151711744 a.toInt

theorem DigitOK.upper {a : Int64} (ha : DigitOK a) :
    Mag 268435456 (hi30 a).toInt := by
  rw [hi30_exact]
  unfold DigitOK Mag at *
  omega

theorem lower_mag (a : Int64) : Mag 1073741824 (lo30 a).toInt := by
  rw [lo30_exact, hi30_exact]
  unfold Mag
  omega

private def top (a b : Int64) := (hi30 a).toInt*(hi30 b).toInt
private def mid (a b : Int64) :=
  (hi30 a).toInt*(lo30 b).toInt + (lo30 a).toInt*(hi30 b).toInt
private def bot (a b : Int64) := (lo30 a).toInt*(lo30 b).toInt

private theorem top_mag {a b : Int64} (ha : DigitOK a) (hb : DigitOK b) :
    Mag 72057594037927936 (top a b) := ha.upper.mul hb.upper

private theorem mid_mag {a b : Int64} (ha : DigitOK a) (hb : DigitOK b) :
    Mag 576460752303423488 (mid a b) :=
  (ha.upper.mul (lower_mag b)).add ((lower_mag a).mul hb.upper)

private theorem bot_mag (a b : Int64) :
    Mag 1152921504606846976 (bot a b) := (lower_mag a).mul (lower_mag b)

private theorem expand (a b : Int64) :
    a.toInt*b.toInt =
      top a b * 1073741824^2 + mid a b * 1073741824 + bot a b := by
  unfold top mid bot
  rw [lo30_exact, lo30_exact]
  ring

private theorem carries (h m l : Int64) (H M L : ℤ)
    (hh : h.toInt = H) (hm : m.toInt = M) (hl : l.toInt = L)
    (bh : Mag 216172782113783808 H) (bm : Mag 1729382256910270464 M)
    (bl : Mag 3458764513820540928 L) :
    0 ≤ h + hi30 (m + hi30 l) ↔ 0 ≤ H * 1073741824^2 + M * 1073741824 + L := by
  rw [Int64.le_iff_toInt_le, Int64.toInt_zero, Int64.toInt_add, hi30_exact,
    Int64.toInt_add, hi30_exact, hh, hm, hl]
  unfold Mag at *
  have h₁ : (M + L / 1073741824).bmod (2^64) = M + L / 1073741824 :=
    Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)
  rw [h₁, Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)]
  norm_num
  omega

theorem dominant_exact {a x b y c z : Int64} (ha : DigitOK a) (hx : DigitOK x)
    (hb : DigitOK b) (hy : DigitOK y) (hc : DigitOK c) (hz : DigitOK z) :
    dominant a x b y c z = true ↔ b.toInt*y.toInt + c.toInt*z.toInt ≤ a.toInt*x.toInt := by
  have th := ((top_mag ha hx).sub (top_mag hb hy)).sub (top_mag hc hz)
  have tm := ((mid_mag ha hx).sub (mid_mag hb hy)).sub (mid_mag hc hz)
  have tl := ((bot_mag a x).sub (bot_mag b y)).sub (bot_mag c z)
  simp only [dominant, decide_eq_true_eq]
  refine (carries _ _ _ _ _ _ ?_ ?_ ?_ th tm tl).trans ?_
  · simp only [Int64.toInt_sub, Int64.toInt_mul, Int.bmod_sub_bmod, Int.sub_bmod_bmod]
    exact th.exact (by decide)
  · simp only [Int64.toInt_sub, Int64.toInt_add, Int64.toInt_mul, Int.bmod_sub_bmod,
      Int.sub_bmod_bmod, Int.bmod_add_bmod, Int.add_bmod_bmod]
    exact tm.exact (by decide)
  · simp only [Int64.toInt_sub, Int64.toInt_mul, Int.bmod_sub_bmod, Int.sub_bmod_bmod]
    exact tl.exact (by decide)
  · rw [expand b y, expand c z, expand a x]
    norm_num
    omega

end Sq28.Discrete
