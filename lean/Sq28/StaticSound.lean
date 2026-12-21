import Sq28.Lines

/-! Static rules initialize every active bin with the box and keep
its witness under any number of passes. -/
namespace Sq28.Discrete

theorem packed_ok {r : Rule} {p : V} (h : r.all planeOK = true) (hr : Hits r p) :
    Valid (packRule r) ∧ Satisfies (packRule r) p := by
  have hh (v) (hv : v ∈ r) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h v hv)
  constructor
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    exact (hh v hv).1
  · obtain ⟨v,hv,hp⟩ := hr
    exact ⟨packPlane v,List.mem_map.mpr ⟨v,hv,rfl⟩,by
      rw [beq_iff_eq.mp (hh v hv).2]
      exact hp⟩

theorem Basis.rules_checked {b : Basis} (h : b.ok = true) (active : Active) :
    ∀ r ∈ b.rules active, r.all planeOK = true := by
  simp only [Basis.ok,Bool.and_eq_true,List.all_eq_true] at h
  intro r hr
  apply List.all_eq_true.mpr
  rcases List.mem_append.mp hr with hr|hr
  · exact h.1.2 r hr
  · obtain ⟨e,he,hr⟩ := List.mem_flatMap.mp hr
    split at hr
    · rw [List.mem_singleton.mp hr]
      exact (h.2 e he).1
    · exact (h.2 e he).2 r hr

theorem basis_hits {g : Grid} {active : Active} {i : Label} {x : Pose}
    (hp : Static g marks active i x) :
    ∀ r ∈ (basisFor (source g) i x.bin).rules active, Hits r x.z := by
  intro r hr
  simp only [Basis.rules, basisFor, source, List.mem_append] at hr
  rcases hr with h|h
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    exact hp.2.2.1 k (List.mem_range.mp hk)
  · obtain ⟨e,he,hr⟩ := List.mem_flatMap.mp h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
    have hij : i ≠ j := bne_iff_ne.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp hj).2).1
    dsimp only at hr
    split at hr
    · rename_i hj
      rw [List.mem_singleton.mp hr]
      exact (hp.2.2.2 j hij).1 hj
    · rename_i hj
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hr
      obtain ⟨hk,hs⟩ := List.mem_filter.mp hk
      exact (hp.2.2.2 j hij).2 (Bool.eq_false_iff.mpr hj) k (List.mem_range.mp hk) hs

theorem basis_rules {g : Grid} {active : Active} {i : Label} {x : Pose}
    (hg : Ready g) (hp : Static g marks active i x) :
    RulesOK (((basisFor (source g) i x.bin).rules active).map packRule) x.z := by
  intro u hu
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  exact packed_ok (Basis.rules_checked (hg.basis i hp.1) _ r hr) (basis_hits hp r hr)

def Preserves (D : Poly → Prop) (rs : List Fans) :=
  ∀ r ∈ rs, ∀ {s q}, D s → clip s r = some q → D q

theorem onePass_preserves {D : Poly → Prop} {rs : List Fans} (hr : Preserves D rs)
    {s : Poly} (hs : D s) : D ((onePass s rs).getD s) := by
  induction rs generalizing s with
  | nil => exact hs
  | cons r rs ih =>
    have rest : Preserves D rs := fun t ht => hr t (List.mem_cons_of_mem _ ht)
    rw [onePass]
    cases h : clip s r with
    | none => exact ih rest hs
    | some q =>
      have hq := hr r (by simp) hs h
      cases q with
      | nil => exact hq
      | cons a q => exact ih rest hq

theorem static_preserves {D : Poly → Prop} {rs : List Fans} (hr : Preserves D rs)
    {s : Poly} (hs : D s) (n : ℕ) : D (staticClip rs s n) := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih =>
    have hv := onePass_preserves hr hs
    rw [staticClip]
    cases h : onePass s rs with
    | none => exact hs
    | some q =>
      rw [h,Option.getD_some] at hv
      cases q with
      | nil => exact hv
      | cons a q => exact ih hv

theorem static_sized {s : Poly} (rs : List Fans) (hs : Sized s) (n : ℕ) :
    Sized (staticClip rs s n) :=
  static_preserves (D := Sized) (fun _ _ _ _ _ hc => clip_sized hc) hs n

theorem static_covers {s : Poly} {rs : List Fans} {p : V} (hr : RulesOK rs p)
    (hs : Covers s p) (n : ℕ) : Covers (staticClip rs s n) p :=
  static_preserves (D := fun q => Covers q p) (fun r h _ _ hq hc =>
    clip_covers hq (hr r h).1 (hr r h).2 hc) hs n

theorem start_sized {g : Grid} (hg : Ready g) (active : Active) (i : Label)
    {a : ℕ} (ha : a < g.K) :
    Sized (startZone active (a,basisFor (source g) i a)).shape := by
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hg.basis i ha)).1).1
  simp only [boxOK, Bool.and_eq_true] at h
  exact static_sized _ (corner_sized h.1.1.1 h.1.1.2) _

theorem start_witness {g : Grid} {active : Active} {i : Label} {x : Pose}
    (hg : Ready g) (hp : Static g marks active i x) :
    Represents (startZone active (x.bin,basisFor (source g) i x.bin)) x := by
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hg.basis i hp.1)).1).1
  have hr := basis_rules hg hp
  exact ⟨rfl,static_covers hr (box_covers h hp.2.1) 3,hr⟩

theorem initial_fits {g : Grid} {active : Active} {i : Label} {x : Pose}
    (hg : Ready g) (hp : Static g marks active i x) :
    Fits (startTile (table (source g)) active i) x := by
  simp only [startTile,table,Array.getElem?_ofFn,dite_eq_left i.isLt,Option.getD_some,
    Fin.eta]
  constructor
  · intro z hz
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hz).1
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    exact start_sized hg _ _ (List.mem_range.mp ha)
  · have h := start_witness hg hp
    refine ⟨_,List.mem_filter.mpr ⟨?_,?_⟩,h⟩
    · exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨x.bin,List.mem_range.mpr hp.1,rfl⟩,rfl⟩
    · simpa using h.cover.nonempty

end Sq28.Discrete
