import Sq28.Arithmetic

/-! The quotient estimate uses high words only. Its exact residual fits
a signed word even when the two separate products do not. -/
namespace Sq28.Discrete

private theorem adjusted (n d : ℤ) (hd : 0 < d) :
    (if n < 0 then n - (d-1) else n).tdiv d = n / d := by
  split
  · rename_i h
    rw [show n-(d-1) = -(-n+d-1) by ring, Int.neg_tdiv,
      Int.tdiv_eq_ediv_of_nonneg (by omega)]
    symm
    rw [Int.ediv_eq_iff_of_pos hd, neg_mul]
    have h₁ := (Int.ediv_eq_iff_of_pos (x := -n+d-1) hd).mp rfl
    omega
  · exact Int.tdiv_eq_ediv_of_nonneg (by omega)

private theorem not_neg_one {x : Int64} (h : 0 ≤ x.toInt) : x ≠ -1 := by
  intro he
  rw [he] at h
  exact (by decide : ¬(0 ≤ (-1 : Int64).toInt)) h

theorem down_exact {n d : Int64} (hn : Mag 288230376151711744 n.toInt)
    (hd : 0 < d.toInt) (he : d.toInt ≤ 144115188075855872) :
    (down n d).toInt = n.toInt / d.toInt := by
  rw [down, Int64.toInt_div_of_ne_right _ _ (not_neg_one hd.le),
    ← adjusted _ _ hd]
  simp only [Int64.lt_iff_toInt_lt, Int64.toInt_zero]
  congr 1
  split
  · simp only [Int64.toInt_sub, Int.sub_bmod_bmod]
    change (n.toInt - (d.toInt - 1)).bmod (2^64) = _
    unfold Mag at hn
    apply Int.bmod_eq_of_le <;> norm_num <;> omega
  · rfl

theorem quotient_bound {w d t : ℤ} (hw : 0 ≤ w) (hwd : w ≤ d)
    (ht : Mag 33554432 t) (hd : 0 < d) : Mag 33554432 (w * t / d) := by
  have h₁ : Mag (33554432*d) (w*t) := by
    rw [mul_comm 33554432]
    exact (show Mag d w from ⟨by omega,hwd⟩).mul ht
  refine ⟨(Int.le_ediv_iff_mul_le hd).mpr ?_, (Int.ediv_le_iff_le_mul hd).mpr ?_⟩
  · rw [neg_mul]
    exact h₁.1
  · exact lt_of_le_of_lt h₁.2 (lt_add_of_pos_right _ hd)

private theorem approx (x y t : ℤ) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 68719476736) (ht : Mag 33554432 t) :
    Mag 33554432 ((x*t).tdiv y) ∧ Mag 68719476736 (x*t - (x*t).tdiv y * y) := by
  by_cases h : y = 0
  · have hx' : x = 0 := by omega
    subst y x
    simp [Mag]
  have hy' : 0 < y := by omega
  constructor
  · have hm : Mag (33554432*y) (x*t) := by
      rw [mul_comm 33554432]
      exact (show Mag y x from ⟨by omega,hxy⟩).mul ht
    have h₁ := Int.tdiv_le_tdiv hy' hm.1
    have h₂ := Int.tdiv_le_tdiv hy' hm.2
    rw [Int.neg_tdiv, Int.mul_tdiv_cancel _ h] at h₁
    rw [Int.mul_tdiv_cancel _ h] at h₂
    exact ⟨h₁,h₂⟩
  · have h₁ := Int.tmod_lt_of_pos (x*t) hy'
    have h₂ := Int.tmod_lt_of_pos (-(x*t)) hy'
    rw [Int.neg_tmod] at h₂
    have h₃ := Int.tdiv_mul_add_tmod (x*t) y
    unfold Mag
    omega

private theorem residual (w d t : ℤ) (hw : 0 ≤ w) (hwd : w ≤ d)
    (hd : d ≤ 144115188075855872) (ht : Mag 33554432 t) :
    let q := (w / 2097152 * t).tdiv (d / 2097152)
    Mag 288230376151711744 (w*t - q*d) := by
  let q := (w / 2097152 * t).tdiv (d / 2097152)
  have hxy := Int.ediv_le_ediv (by decide : (0:ℤ) < 2097152) hwd
  obtain ⟨hq,hr⟩ := approx (w/2097152) (d/2097152) t (by omega) hxy (by omega) ht
  have hw' : Mag 2097152 (w - w/2097152*2097152) := by unfold Mag; omega
  have hd' : Mag 2097152 (d - d/2097152*2097152) := by unfold Mag; omega
  have hu := ((hr.mul (show Mag 2097152 2097152 by unfold Mag; decide)).add (hw'.mul ht)).sub (hq.mul hd')
  change Mag 288230376151711744 (w*t - q*d)
  rw [show w*t - q*d =
    (w/2097152*t - q*(d/2097152))*2097152 + (w-w/2097152*2097152)*t -
    q*(d-d/2097152*2097152) by ring]
  exact hu.weaken (by decide)

theorem interpolate_exact {w t d : Int64}
    (hw : 0 ≤ w.toInt) (hwd : w.toInt ≤ d.toInt)
    (hd : 0 < d.toInt) (he : d.toInt ≤ 144115188075855872) (ht : Mag 33554432 t.toInt) :
    (interpolate w t d).toInt = w.toInt*t.toInt / d.toInt := by
  let q := ((w >>> 21) * t) / (d >>> 21)
  have hq : q.toInt = (w.toInt/2097152*t.toInt).tdiv (d.toInt/2097152) := by
    rw [show q = _ from rfl, Int64.toInt_div_of_ne_right _ _
      (not_neg_one (by rw [shr21_exact]; omega)), Int64.toInt_mul, shr21_exact, shr21_exact]
    have hx : Mag 68719476736 (w.toInt/2097152) := by unfold Mag; omega
    rw [(hx.mul ht).exact (by decide)]
  have hr : Mag 288230376151711744 (w.toInt*t.toInt-q.toInt*d.toInt) := by
    rw [hq]
    exact residual _ _ _ hw hwd he ht
  have hv : (w*t-q*d).toInt = w.toInt*t.toInt-q.toInt*d.toInt := by
    simp only [Int64.toInt_mul, Int64.toInt_sub, Int.bmod_sub_bmod, Int.sub_bmod_bmod]
    exact hr.exact (by decide)
  change (q + down (w*t-q*d) d).toInt = _
  rw [Int64.toInt_add, down_exact (hv.symm ▸ hr) hd he, hv,
    Int.sub_mul_ediv_right _ _ hd.ne', add_sub_cancel]
  exact (quotient_bound hw hwd ht hd).exact (by decide)

end Sq28.Discrete
