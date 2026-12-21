import Sq28.TileSound
import Sq28.Barrier

/-! The board invariant is independent of scheduling. A source may
be read before other tiles are updated, and a broadcast may be skipped. -/
namespace Sq28.Discrete

def RealBoard (A : Active) (p : Label → Pose) (s : Board) :=
  ∀ i, A i = true → Fits (readAt s i).tile (p i)

def Survives (A : Active) (p : Label → Pose) : Option Board → Prop
  | none => False
  | some s => RealBoard A p s

variable {g : Grid} {A : Active} {p : Label → Pose} {s : Board}

theorem board_start (hg : Ready g) (hp : Realized g marks A p) :
    RealBoard A p (initialBoard (table (source g)) A) := by
  intro i hi
  simp only [readAt,initialBoard,Array.getElem?_ofFn,dite_eq_left i.isLt,Fin.eta,hi,
    ite_true,Option.getD_some,owner]
  exact initial_fits hg (hp.1 i hi)

theorem board_set (hs : RealBoard A p s) (i : Label) (o : Owner)
    (ho : A i = true → Fits o.tile (p i)) :
    RealBoard A p (s.setIfInBounds i.val o) := by
  intro j hj
  by_cases h : i = j
  · subst j
    have hv := hs i hj
    rw [readAt, Array.getElem?_setIfInBounds_self]
    split
    · exact ho hj
    · rename_i hbad
      rw [readAt,Array.getElem?_eq_none (Nat.le_of_not_gt hbad)] at hv
      exact hv
  · rw [readAt, Array.getElem?_setIfInBounds_ne (Fin.val_ne_of_ne h)]
    exact hs j hj

theorem board_clean (hs : RealBoard A p s) :
    RealBoard A p (s.map fun o => {o with dirty := false}) := by
  intro i hi
  have hv := hs i hi
  rw [readAt] at hv ⊢
  rw [Array.getElem?_map]
  cases h : s[i.val]? <;> rw [h] at hv <;> exact hv

theorem board_child (hs : RealBoard A p s) (i : Label) (h : Plane)
    (hh : h.Holds (p i).z) : RealBoard A p (child s i h) := by
  exact board_set (board_clean hs) i _ (fun hi => intersect_fits 2 (hs _ hi) hh)

theorem visit_sound {α : Type} {f : Board → α → Option Board}
    (hf : ∀ s i, RealBoard A p s → Survives A p (f s i)) (hs : RealBoard A p s)
    (is : List α) : Survives A p (visit f s is) := by
  induction is generalizing s with
  | nil => exact hs
  | cons i is ih =>
    have hv := hf s i hs
    rw [visit]
    cases he : f s i with
    | none =>
      rw [he] at hv
      exact False.elim hv
    | some t =>
      rw [he] at hv
      exact ih hv

theorem send_sound (hg : Ready g) (hp : Realized g marks A p)
    {j : Label} (hj : A j = true) {zs : Tile} (hz : Fits zs (p j))
    (src : Rect) (i : Label) (hs : RealBoard A p s) :
    Survives A p (sendTo A j src (cap g.K (linesFor (source g)) zs) s i) := by
  simp only [sendTo]
  split
  · exact hs
  · rename_i h
    have hi : A i = true := by
      by_contra hi
      simp [hi] at h
    have hne : i ≠ j := by
      intro he
      simp [he] at h
    split
    · exact hs
    · let rules := fun a : ℕ => (cap g.K (linesFor (source g)) zs)[a]?.getD []
      have hpair := cap_sound hg hz (hp.1 i hi).1 (hp.1 j hj).1 (hp.2 i j hi hj hne)
      have hk := cut_fits (r := rules) 1 (hs i hi) hpair.1 hpair.2
      unfold cutOutput at hk
      cases hc : cutTile rules 1 (readAt s i).tile with
      | none => exact hs
      | some t =>
        rw [hc,Option.getD_some] at hk
        cases t with
        | nil => exact (hk.nonempty rfl).elim
        | cons u t => exact board_set hs i (owner (u::t)) (fun _ => hk)

theorem broadcast_sound (hg : Ready g) (hp : Realized g marks A p)
    (j : Label) (hs : RealBoard A p s) :
    Survives A p (broadcast (table (source g)) A s j) := by
  simp only [broadcast]
  split
  · rename_i h
    have hj := (Bool.and_eq_true_iff.mp h).1
    have hu := hs j hj
    exact visit_sound (fun _ i h' => send_sound hg hp hj hu (readAt s j).box i h')
      (board_set hs j {readAt s j with dirty := false} (fun _ => hu)) _
  · exact hs

theorem propagation (hg : Ready g) (hp : Realized g marks A p)
    (js : List Label) (hs : RealBoard A p s) (n : ℕ) :
    Survives A p (propagate (table (source g)) A js s n) := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih =>
    rw [propagate]
    split
    · have hv := visit_sound (fun _ i h => broadcast_sound hg hp i h) hs js
      cases he : visit (broadcast (table (source g)) A) s js with
      | none =>
        rw [he] at hv
        exact False.elim hv
      | some t =>
        rw [he] at hv
        exact ih hv
    · exact hs

end Sq28.Discrete
