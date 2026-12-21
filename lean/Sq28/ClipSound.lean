import Sq28.Rounding

/-! Closed union clipping. At any separating direction of the proposed
point cloud, the two traversals of the supporting line give incompatible
signs of the same determinant. This also covers vertices on the line. -/
noncomputable section
namespace Sq28.Discrete

theorem retained_point {a : P} {s : Poly} {r : Fans} (ha : a ∈ s) (hh : hits r a = true) :
    a ∈ cloud s r := by
  obtain ⟨b,hb⟩ := outgoing ha
  refine List.mem_flatMap.mpr ⟨(a,b),hb,?_⟩
  cases h : hits r b <;> simp [retained,hh,h]

theorem retained_cell {a b : P} {s : Poly} {r : Fans}
    (he : (a,b) ∈ edges s ∨ (b,a) ∈ edges s)
    (ha : hits r a = false) (hb : hits r b = true) :
    ∀ v ∈ crossCell r a b, v ∈ cloud s r := by
  intro v hv
  rcases he with h|h
  · exact List.mem_flatMap.mpr ⟨(a,b),h,by simpa [retained,ha,hb] using hv⟩
  · exact List.mem_flatMap.mpr ⟨(b,a),h,by simp [retained,ha,hb,hv]⟩

private theorem weighted {s t X Y F G : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (hx : 0 < X) (hr : t*X ≤ Y*s) (hg : G < 0) (h : X*G+Y*F < 0) :
    s*G+t*F < 0 := by
  rcases le_total F 0 with hf|hf
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hs hg)
      (mul_nonpos_of_nonneg_of_nonpos ht hf)
  · apply neg_of_mul_neg_right _ hx.le
    linarith only [mul_le_mul_of_nonneg_right hr hf, mul_neg_of_pos_of_neg hs h]

private theorem crossing_bound {w : Ratio} {p : V} {a b : P} {h : Wall}
    (hw : Proper w) (ha : small a = true) (hb : small b = true) (hh : good h = true)
    (hk : Above w (trial a b h)) (hp : h.plane.Holds p) :
    gain p (vec h.d.z) b * w.X ≤ w.Y * (-gain p (vec h.d.z) a) := by
  unfold Above trial at hk
  dsimp only at hk
  rw [neg_gap_int hh ha] at hk
  have h₀ : ((gap h b).toInt:ℝ) * w.X ≤ w.Y * (-(gap h a).toInt : ℤ) := by
    unfold Ratio.X Ratio.Y
    exact_mod_cast hk
  rw [Int.cast_neg,gap_real hh ha,gap_real hh hb] at h₀
  change (h.t.toInt:ℝ) ≤ dot (vec h.d.z) p at hp
  rw [gain, gain, dot_sub, dot_sub]
  exact le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hp _) hw.x.le)
    (le_trans h₀ (mul_le_mul_of_nonneg_left (neg_le_neg (sub_le_sub_left hp _)) hw.y))

private theorem cross_sign {p f : V} {a b : P} {s : Poly} {r : Fans} {h : Wall}
    (hr : Valid r) (hh : h ∈ r) (hp : h.plane.Holds p) (hs : Sized s)
    (he : (a,b) ∈ edges s ∨ (b,a) ∈ edges s)
    (ha : gain p (vec h.d.z) a < 0) (hb : 0 ≤ gain p (vec h.d.z) b)
    (hneg : ∀ v ∈ cloud s r, gain p f v < 0) :
    0 < wedge (vec h.d.z) f * atEdge p a b := by
  have hmem : a ∈ s ∧ b ∈ s := by
    rcases he with h|h
    · exact ends h
    · exact (ends h).symm
  have sa := hs a hmem.1
  have sb := hs b hmem.2
  have g := hit_of_projection hr sb hh hp hb
  have hit := (hit_iff hr sb).mpr ⟨h,hh,g⟩
  have bg := hneg b (retained_point hmem.2 hit)
  have id : - (wedge (vec h.d.z) f * atEdge p a b) =
      (-gain p (vec h.d.z) a)*gain p f b + gain p (vec h.d.z) b*gain p f a := by
    unfold wedge atEdge gain dot
    unfold wedge
    ring
  apply neg_lt_zero.mp
  rw [id]
  cases ho : hits r a with
  | true =>
    have ag := hneg a (retained_point hmem.1 ho)
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (neg_pos.mpr ha) bg)
      (mul_nonpos_of_nonneg_of_nonpos hb ag.le)
  | false =>
    have hinit : Proper ⟨1,0⟩ := by constructor <;> decide
    obtain ⟨hw,_,hw'⟩ := best_ok hinit sa sb hr (rejection hr sa ho)
    have bd := crossing_bound hw sa sb (hr _ hh) (hw' h hh g) hp
    refine weighted (neg_pos.mpr ha) hb hw.x bd bg (rounded_neg hw sa sb ?_)
    exact fun v hv => hneg _ (retained_cell he ho hit v hv)

theorem cloud_support {s : Poly} {r : Fans} {p : V} (hs : Covers s p)
    (hr : Valid r) (hp : Satisfies r p) : Support (cloud s r) p := by
  obtain ⟨h,hh,hhp⟩ := hp
  intro f
  by_contra! hn
  obtain ⟨u,hu,gu⟩ := hs.support f
  obtain ⟨v,hv,gv⟩ := hs.support (vec h.d.z)
  have hu' : gain p (vec h.d.z) u < 0 := by
    by_contra! hge
    have hhit := (hit_iff hr (hs.sized u hu)).mpr
      ⟨h,hh,hit_of_projection hr (hs.sized u hu) hh hhp hge⟩
    exact (hn u (retained_point hu hhit)).not_ge gu
  rcases le_total (wedge (vec h.d.z) f) 0 with hx|hx
  · have step : ∀ e ∈ edges s, gain p (vec h.d.z) e.1 < 0 → gain p (vec h.d.z) e.2 < 0 := by
      intro e he ha
      by_contra! hb
      have hpos := cross_sign hr hh hhp hs.sized (Or.inl he) ha hb hn
      exact hpos.not_ge (mul_nonpos_of_nonpos_of_nonneg hx (hs.left _ he))
    exact (cyclic (fun a => gain p (vec h.d.z) a < 0) step hu hu' v hv).not_ge gv
  · have step : ∀ e ∈ edges s, 0 ≤ gain p (vec h.d.z) e.1 → 0 ≤ gain p (vec h.d.z) e.2 := by
      intro e he ha
      by_contra! hb
      have hpos := cross_sign hr hh hhp hs.sized (Or.inr he) hb ha hn
      rw [swap_edge p e.1 e.2] at hpos
      exact hpos.not_ge (mul_nonpos_of_nonneg_of_nonpos hx (neg_nonpos.mpr (hs.left _ he)))
    exact hu'.not_ge (cyclic (fun a => 0 ≤ gain p (vec h.d.z) a) step hv gv u hu)

theorem clip_sized {s q : Poly} {r : Fans} (hc : clip s r = some q) : Sized q := by
  unfold clip at hc
  split at hc
  · contradiction
  split at hc
  · dsimp only at hc
    split at hc
    · rename_i h
      cases hc
      exact accept_sized h
    · contradiction
  · cases hc
    simp [Sized]

theorem clip_covers {s q : Poly} {p : V} {r : Fans} (hs : Covers s p) (hr : Valid r)
    (hp : Satisfies r p) (hc : clip s r = some q) : Covers q p := by
  have any : s.any (hits r) = true := by
    obtain ⟨h,hh,hhp⟩ := hp
    obtain ⟨u,hu,gu⟩ := hs.support (vec h.d.z)
    have su := hs.sized u hu
    exact List.any_eq_true.mpr ⟨u,hu,(hit_iff hr su).mpr
      ⟨h,hh,hit_of_projection hr su hh hhp gu⟩⟩
  simp only [clip,any,ite_true] at hc
  split at hc
  · contradiction
  split at hc
  · rename_i h
    cases hc
    exact accept_covers h (cloud_support hs hr hp)
  · contradiction

end Sq28.Discrete
