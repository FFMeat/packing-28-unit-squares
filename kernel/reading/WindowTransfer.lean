module
public import Window
public import Classify

@[expose] public section

/-! Transfer the split across grids at the original real centers. -/
noncomputable section
namespace Kernel28.Division
open Sq28 Sq28.Discrete

def Ruled (m : ℕ) (qs : List Cut) : Prop :=
  ∀ L : ℝ, L ≤ Global.board → ∀ F, Global.Placed L (enabled m) F →
    follow (fun i => Global.center (F i)) qs → False

variable {m n : ℕ} {qs : List Cut} {g : Grid}

theorem transfer (valid : Global.Good g) (e : Leaf g m qs) : Ruled m qs := by
  intro L hL F f path
  obtain ⟨p,hp,hz,_⟩ := f.realize valid hL
  apply e p hp
  rw [funext hz]
  exact path

theorem extend (sub : ∀ i, enabled m i = true → enabled n i = true)
    (e : Ruled m qs) : Ruled n qs := fun L h F f => e L h F (f.subset sub)

theorem combine {i : Label} {v : Bool} {s : Fin 33554432}
    (a : Ruled m (split i v s qs false)) (b : Ruled m (split i v s qs true)) :
    Ruled m qs := by
  intro L hL F f path
  exact (cover _ path i v s).elim (a L hL F f) (b L hL F f)

theorem finish (clear : Ruled m []) : Blocked (enabled m) :=
  fun L h F f => clear L h F f (by simp [follow])

#print axioms transfer
#print axioms combine
#print axioms finish
end Kernel28.Division
