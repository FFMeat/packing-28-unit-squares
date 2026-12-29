module
public import Tally
public import WindowReference

@[expose] public section

/-! Interpret the entire discrete certificate at the actual real centers. -/
noncomputable section
namespace Kernel28.Tally
open Sq28 Sq28.Discrete Division

variable {g : Grid} {m : ℕ} {qs : List Cut}

theorem Tree.sound (tree : Tree g m qs) :
    ∀ p, Realized g marks (enabled m) p → follow (fun i => (p i).z) qs →
      m = focusMask ∧ InBoxes refPos (enabled m) p 1749996 := by
  induction tree with
  | exclude on table pages =>
    exact fun p a w => False.elim (Division.empty on table (pages _ batch) p a w)
  | retain ref table pages =>
    subst m
    exact fun p a w => ⟨rfl,enclosure table (pages _ batch) p a w⟩
  | @divide i v s path _ _ left right =>
    intro p a w
    exact (cover _ w i v s).elim (left p a) (right p a)

theorem Tree.discrete (tree : Tree g m []) (valid : g ∈ mainGrids) : Result m := by
  by_cases h : m = focusMask
  · subst m
    exact from_whole valid (fun p a w => (tree.sound p a w).2)
  · exact close valid (fun p a w => h (tree.sound p a w).1)

#print axioms Tree.sound
#print axioms Tree.discrete
end Kernel28.Tally
