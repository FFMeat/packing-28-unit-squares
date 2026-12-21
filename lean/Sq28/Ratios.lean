import Sq28.Wide
import Sq28.Cyclic

/-! A hit at the second endpoint gives a candidate intersection.
Maximizing B/A moves toward the rejected endpoint. -/
namespace Sq28.Discrete

def Valid (r : Fans) : Prop := ∀ h ∈ r, good h = true
def Satisfies (r : Fans) (p : V) : Prop := ∃ h ∈ r, h.plane.Holds p

theorem gap_mag {h : Wall} {a : P} (hh : good h = true) (ha : small a = true) :
    Mag 72057594037927936 ((prod h.d a).toInt - h.t.toInt) := by
  obtain ⟨hd,ht⟩ := (good_spec _).mp hh
  rw [prod_exact hd ha]
  exact ((prod_mag hd ha).sub ht).weaken (by decide)

theorem gap_int {h : Wall} {a : P} (hh : good h = true) (ha : small a = true) :
    (gap h a).toInt = (prod h.d a).toInt - h.t.toInt := by
  rw [gap, Int64.toInt_sub]
  exact (gap_mag hh ha).exact (by decide)

theorem gap_real {h : Wall} {a : P} (hh : good h = true) (ha : small a = true) :
    ((gap h a).toInt : ℝ) = dot (vec h.d.z) a.v - (h.t.toInt : ℝ) := by
  rw [gap_int hh ha, prod_exact ((good_spec _).mp hh).1 ha, Int.cast_sub, cast_ip]
  rfl

theorem gap_size {h : Wall} {a : P} (hh : good h = true) (ha : small a = true) :
    Mag 72057594037927936 (gap h a).toInt := by
  rw [gap_int hh ha]
  exact gap_mag hh ha

theorem hit_iff {r : Fans} {a : P} (hr : Valid r) (ha : small a = true) :
    hits r a = true ↔ ∃ h ∈ r, 0 ≤ (gap h a).toInt := by
  simp only [hits, List.any_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le]
  apply exists_congr
  intro h
  apply and_congr_right
  intro hh
  rw [gap_int (hr h hh) ha, sub_nonneg]

theorem rejection {r : Fans} {a : P} (hr : Valid r) (ha : small a = true)
    (ho : hits r a = false) : ∀ h ∈ r, (gap h a).toInt < 0 := by
  intro h hh
  by_contra! hn
  have := (hit_iff hr ha).mpr ⟨h,hh,hn⟩
  simp [ho] at this

theorem hit_of_projection {r : Fans} {a : P} {p : V} {h : Wall}
    (hr : Valid r) (ha : small a = true) (hh : h ∈ r) (hp : h.plane.Holds p)
    (hg : 0 ≤ gain p (vec h.d.z) a) : 0 ≤ (gap h a).toInt := by
  change (h.t.toInt : ℝ) ≤ dot (vec h.d.z) p at hp
  rw [gain,dot_sub] at hg
  have : (0 : ℝ) ≤ (gap h a).toInt := by
    rw [gap_real (hr h hh) ha]
    exact sub_nonneg.mpr (hp.trans (sub_nonneg.mp hg))
  exact_mod_cast this

structure Proper (w : Ratio) : Prop where
  xpos : 0 < w.x.toInt
  ynonneg : 0 ≤ w.y.toInt
  xle : w.x.toInt ≤ 72057594037927936
  yle : w.y.toInt ≤ 72057594037927936

def Above (w v : Ratio) : Prop := v.y.toInt * w.x.toInt ≤ w.y.toInt * v.x.toInt

theorem Above.refl (w : Ratio) : Above w w := le_rfl

theorem Above.trans {w v u : Ratio} (hw : Proper w) (hv : Proper v) (hu : Proper u)
    (h : Above w v) (k : Above v u) : Above w u := by
  unfold Above at *
  apply le_of_mul_le_mul_left _ hv.xpos
  linarith only [mul_le_mul_of_nonneg_left h hu.xpos.le, mul_le_mul_of_nonneg_left k hw.xpos.le]

def trial (a b : P) (h : Wall) : Ratio := ⟨-gap h a, gap h b⟩

theorem neg_gap_int {h : Wall} {a : P} (hh : good h = true) (ha : small a = true) :
    (-gap h a).toInt = -(gap h a).toInt := by
  have hm := gap_size hh ha
  unfold Mag at hm
  rw [Int64.toInt_neg]
  apply Int.bmod_eq_of_le <;> norm_num <;> omega

theorem trial_ok {h : Wall} {a b : P} (hh : good h = true) (ha : small a = true)
    (hb : small b = true) (h₁ : (gap h a).toInt < 0) (h₂ : 0 ≤ (gap h b).toInt) :
    Proper (trial a b h) := by
  have hx := (gap_size hh ha).1
  have hy := (gap_size hh hb).2
  constructor <;> simp only [trial, neg_gap_int hh ha] <;> omega

private theorem compare_exact {w v : Ratio} (hw : Proper w) (hv : Proper v) :
    dominant w.y v.x v.y w.x 0 0 = true ↔ Above w v := by
  rcases hw with ⟨ha,hb,hc,hd⟩
  rcases hv with ⟨he,hf,hg,hh⟩
  rw [dominant_exact] <;> first
    | simp [Above]
    | unfold DigitOK Mag; (try simp only [Int64.toInt_zero]); omega

private theorem improve_ok {a b : P} {w : Ratio} {h : Wall}
    (hw : Proper w) (ha : small a = true) (hb : small b = true)
    (hh : good h = true) (hn : (gap h a).toInt < 0) :
    Proper (improve a b w h) ∧ Above (improve a b w h) w ∧
      (0 ≤ (gap h b).toInt → Above (improve a b w h) (trial a b h)) := by
  simp only [improve]
  split
  · rename_i hlt
    have : (gap h b).toInt < 0 := Int64.lt_iff_toInt_lt.mp hlt
    exact ⟨hw,Above.refl w,fun k => (this.not_ge k).elim⟩
  · rename_i hge
    have hg : 0 ≤ (gap h b).toInt := Int64.le_iff_toInt_le.mp (Int64.not_lt.mp hge)
    have ht := trial_ok hh ha hb hn hg
    have he := compare_exact hw ht
    split
    · rename_i yes
      exact ⟨hw, Above.refl w, fun _ => he.mp yes⟩
    · rename_i no
      exact ⟨ht, (lt_of_not_ge (mt he.mpr no)).le, fun _ => Above.refl _⟩

theorem best_ok {a b : P} {w : Ratio} {r : Fans}
    (hw : Proper w) (ha : small a = true) (hb : small b = true)
    (hr : Valid r) (hn : ∀ h ∈ r, (gap h a).toInt < 0) :
    let u := r.foldl (improve a b) w
    Proper u ∧ Above u w ∧ ∀ h ∈ r, 0 ≤ (gap h b).toInt → Above u (trial a b h) := by
  induction r generalizing w with
  | nil => exact ⟨hw,Above.refl _,by simp⟩
  | cons h r ih =>
    have hh := hr h (by simp)
    have h₁ := hn h (by simp)
    obtain ⟨hu,huv,hut⟩ := improve_ok hw ha hb hh h₁
    obtain ⟨hz,hzu,hzt⟩ := ih hu (fun k hk => hr k (by simp [hk]))
      (fun k hk => hn k (by simp [hk]))
    refine ⟨hz,Above.trans hz hu hw hzu huv,?_⟩
    intro k hk h₂
    rcases List.mem_cons.mp hk with rfl|hk
    · exact Above.trans hz hu (trial_ok hh ha hb h₁ h₂) hzu (hut h₂)
    · exact hzt k hk h₂

end Sq28.Discrete
