import Sq28.PropagateSound

/-! Split and capture proofs. Correctness is independent of the split
heuristic and of how much of the allotted budget remains. -/
namespace Sq28.Discrete

variable {g : Grid} {A : Active} {p : Label → Pose} {s : Board}

theorem box_supported {b : Box} {x : V} {q : Poly}
    (h : Support q x) (hq : ∀ v ∈ q, inBox b v.z = true) : b.Has x := by
  have hv (v) (hm : v ∈ q) : b.Has v.v := by
    have hh := of_decide_eq_true (hq v hm)
    exact ⟨Int.cast_le.mpr hh.1,Int.cast_le.mpr hh.2.1,
      Int.cast_le.mpr hh.2.2.1,Int.cast_le.mpr hh.2.2.2⟩
  obtain ⟨a,ha,h₁⟩ := h (-ex)
  obtain ⟨d,hd,h₂⟩ := h ex
  obtain ⟨c,hc,h₃⟩ := h (-ey)
  obtain ⟨e,he,h₄⟩ := h ey
  simp only [gain, dot_sub, neg_dot, ex_dot, ey_dot] at h₁ h₂ h₃ h₄
  exact ⟨(hv a ha).1.trans (by linarith only [h₁]), (sub_nonneg.mp h₂).trans (hv d hd).2.1,
    (hv c hc).2.2.1.trans (by linarith only [h₃]), (sub_nonneg.mp h₄).trans (hv e he).2.2.2⟩

theorem in_ids {i : Label} (h : A i = true) : i ∈ ids A :=
  List.mem_filter.mpr ⟨List.mem_finRange _,h⟩

theorem confined_sound {ref : Marks} {r : ℤ} (hs : RealBoard A p s)
    (h : confined s A ref r = true) : InBoxes ref A p r := by
  intro i hi
  obtain ⟨z,hz,hv⟩ := (hs _ hi).witness
  have hc := List.all_eq_true.mp (List.all_eq_true.mp h i (in_ids hi)) z hz
  exact box_supported hv.cover.support (List.all_eq_true.mp hc)

theorem angles_sound {up : Active} (hs : RealBoard A p s)
    (h : angles g s A up = true) : ∀ i, A i = true → g.angleOK (up i) (p i).bin = true := by
  intro i hi
  obtain ⟨z,hz,hv⟩ := (hs _ hi).witness
  rw [← hv.bin]
  exact List.all_eq_true.mp (List.all_eq_true.mp h i (in_ids hi)) z hz

theorem alternatives (h : Plane) (x : V) : h.Holds x ∨ (reversePlane h).Holds x := by
  simp [Plane.Holds,reversePlane,vec,dot]
  by_contra! hn
  linarith

theorem occupied (hs : RealBoard A p s) (js : List Label) :
    js.any (fun i => A i && (readAt s i).tile.isEmpty) ≠ true := by
  intro h
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
  obtain ⟨hi,he⟩ := Bool.and_eq_true_iff.mp hi
  exact (hs _ hi).nonempty (List.isEmpty_iff.mp he)

theorem search_sound {ref : Marks} {capture : Bool} {plan : Schedule} {js : List Label}
    {budget depth : ℕ} (hg : Ready g) (hp : Realized g marks A p)
    (hs : RealBoard A p s)
    (h : (search (table (source g)) A ref capture plan js s budget depth).isSome = true) :
    capture = true ∧ InBoxes ref A p 1749996 := by
  induction depth generalizing s budget with
  | zero => simp [search] at h
  | succ depth ih =>
    rw [search] at h
    split at h
    · contradiction
    rw [ite_eq_right (occupied hs js)] at h
    have hv := propagation hg hp js hs plan.rounds
    cases he : propagate (table (source g)) A js s plan.rounds with
    | none =>
      rw [he] at hv
      exact False.elim hv
    | some u =>
      rw [he] at hv h
      change RealBoard A p u at hv
      dsimp only at h
      split at h
      · rename_i hdone
        obtain ⟨hcap,hpos⟩ := Bool.and_eq_true_iff.mp hdone
        exact ⟨hcap,confined_sound hv hpos⟩
      split at h
      · contradiction
      let z := suggest plan.method u js
      cases hleft : search (table (source g)) A ref capture plan js
          (child u z.i z.h) (budget-1) depth with
      | none =>
        rw [hleft] at h
        contradiction
      | some remain =>
        rw [hleft] at h
        rcases alternatives z.h (p z.i).z with h₁|h₂
        · exact ih (board_child hv z.i z.h h₁) (budget := budget-1) (by simp [hleft])
        · exact ih (board_child hv z.i _ h₂) (budget := remain) h

theorem classify_sound {ref : Marks} {capture : Bool} {plan : Schedule} (hg : Ready g)
    (h : (classify (table (source g)) A ref capture plan).isSome = true) :
    Classified g marks ref A capture := by
  intro p hp
  exact search_sound hg hp (board_start hg hp) h

end Sq28.Discrete
