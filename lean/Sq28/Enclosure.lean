import Sq28.Cyclic

/-! Real enclosure by boxes and checked candidate cycles. -/
noncomputable section
namespace Sq28.Discrete

theorem mix_v (a b : P) : (P.mk a.x b.y).v = (a.v.1,b.v.2) := by
  simp [P.v, P.z, vec]

theorem corner_support {a b : P} {p : V}
    (hx : a.v.1 ≤ p.1) (hX : p.1 ≤ b.v.1)
    (hy : a.v.2 ≤ p.2) (hY : p.2 ≤ b.v.2) : Support (corners a b) p := by
  intro f
  rcases le_total 0 f.1 with x|x <;> rcases le_total 0 f.2 with y|y
  · refine ⟨b,by simp [corners],?_⟩
    simp only [gain,dot,Prod.fst_sub,Prod.snd_sub]
    exact add_nonneg (mul_nonneg x (sub_nonneg.mpr hX)) (mul_nonneg y (sub_nonneg.mpr hY))
  · refine ⟨⟨b.x,a.y⟩, by simp [corners], ?_⟩
    simp only [gain,dot,Prod.fst_sub,Prod.snd_sub,mix_v]
    exact add_nonneg (mul_nonneg x (sub_nonneg.mpr hX))
      (mul_nonneg_of_nonpos_of_nonpos y (sub_nonpos.mpr hy))
  · refine ⟨⟨a.x,b.y⟩, by simp [corners], ?_⟩
    simp only [gain,dot,Prod.fst_sub,Prod.snd_sub,mix_v]
    exact add_nonneg (mul_nonneg_of_nonpos_of_nonpos x (sub_nonpos.mpr hx))
      (mul_nonneg y (sub_nonneg.mpr hY))
  · refine ⟨a,by simp [corners],?_⟩
    simp only [gain,dot,Prod.fst_sub,Prod.snd_sub]
    exact add_nonneg (mul_nonneg_of_nonpos_of_nonpos x (sub_nonpos.mpr hx))
      (mul_nonneg_of_nonpos_of_nonpos y (sub_nonpos.mpr hy))

theorem corner_left {a b : P} {p : V}
    (hx : a.v.1 ≤ p.1) (hX : p.1 ≤ b.v.1)
    (hy : a.v.2 ≤ p.2) (hY : p.2 ≤ b.v.2) : Left (corners a b) p := by
  have dx := sub_nonneg.mpr (hx.trans hX)
  have dy := sub_nonneg.mpr (hy.trans hY)
  intro e he
  simp only [corners, edges, path, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl|rfl|rfl|rfl <;>
    simp only [atEdge,wedge,Prod.fst_sub,Prod.snd_sub,mix_v]
  · linarith only [mul_nonneg dx (sub_nonneg.mpr hy)]
  · linarith only [mul_nonneg dy (sub_nonneg.mpr hX)]
  · linarith only [mul_nonneg dx (sub_nonneg.mpr hY)]
  · linarith only [mul_nonneg dy (sub_nonneg.mpr hx)]

theorem corner_sized {a b : P} (ha : small a = true) (hb : small b = true) :
    Sized (corners a b) := by
  obtain ⟨ax,ay⟩ := (small_spec _).mp ha
  obtain ⟨bx,by'⟩ := (small_spec _).mp hb
  intro c hc
  simp only [corners, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl
  · exact ha
  · exact (small_spec _).mpr ⟨bx,ay⟩
  · exact hb
  · exact (small_spec _).mpr ⟨ax,by'⟩

theorem box_covers {b : Box} {p : V} (hb : boxOK b = true) (hp : b.Has p) :
    Covers (corners (narrow b.lo) (narrow b.hi)) p := by
  simp only [boxOK, Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨⟨⟨ha,hb⟩, h⟩, k⟩ := hb
  have ha' : (narrow b.lo).v = vec b.lo := congrArg vec h
  have hb' : (narrow b.hi).v = vec b.hi := congrArg vec k
  refine ⟨corner_sized ha hb, corner_left ?_ ?_ ?_ ?_, corner_support ?_ ?_ ?_ ?_⟩ <;>
    first | rw [ha']; exact hp.1 | rw [ha']; exact hp.2.2.1 |
            rw [hb']; exact hp.2.1 | rw [hb']; exact hp.2.2.2

theorem turn_change (p : V) (a b c : P) :
    atEdge p a b = atEdge c.v a b + gain p (J (a.v - b.v)) c := by
  simp only [atEdge, gain, J, wedge, dot, Prod.fst_sub, Prod.snd_sub]
  ring

theorem fence_left {s q : Poly} {p : V} (hq : Sized q) (hs : Sized s)
    (h : fence q s = true) (hcover : Support s p) : Left q p := by
  intro e he
  obtain ⟨c,hc,hg⟩ := hcover (J (e.1.v-e.2.v))
  obtain ⟨ha,hb⟩ := ends he
  have ht : 0 ≤ orient e.1 e.2 c :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h e he) c hc)
  rw [turn_change p e.1 e.2 c, ← edge_orient (hq _ ha) (hq _ hb) (hs _ hc)]
  have hh : 0 ≤ (orient e.1 e.2 c).toInt := Int64.le_iff_toInt_le.mp ht
  exact add_nonneg (by exact_mod_cast hh) hg

theorem accept_sized {s ps q : Poly} (h : accept s ps q = true) : Sized q := by
  simp only [accept, Bool.and_eq_true, List.all_eq_true] at h
  exact h.1.1.1.2

theorem accept_covers {s ps q : Poly} {p : V} (h : accept s ps q = true)
    (hc : Support ps p) : Covers q p := by
  have hq := accept_sized h
  simp only [accept, Bool.and_eq_true] at h
  have hleft := fence_left hq (List.all_eq_true.mp h.1.1.2) h.2 hc
  exact ⟨hq,hleft,support_of_left hq hleft h.1.2⟩

end Sq28.Discrete
