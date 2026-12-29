module
public import PackedReturn
public import Stream
public import Span

@[expose] public section

/-!
The small checks depend only on discrete data and the Lean core library.
Take the statement proved by one batch as a parameter. This lets all
intervals and all closed splits be assembled before loading real geometry.
The consumer must supply the geometric statement and prove the batch rule.
-/
namespace Kernel28.Tally
open Columns Kernel28.Pure Division Sq28.Discrete

def Rule (s : Setting) (d : Probe.Data) (P : Nat → Prop) :=
  ∀ {n z m lo c depth y : Nat}, check n z m lo c depth = true →
    Rows (localTest s) n z y → Rows (Probe.dynamic d) n z y → Span P lo m

def Pages (s : Setting) (d : Probe.Data) :=
  ∀ P, Rule s d P → Span P 0 (32*s.g.K)

/-- An obstruction or a return. A return is legal only for the stated mask.
Both children are required. The mask and the grid stay fixed at a cut. -/
inductive Tree (g : Grid) (m : Nat) : List Cut → Prop where
  | exclude {k : Label} {d : Probe.Data} {qs : List Cut}
      (on : RootData.enabled m k = true)
      (table : Table g d) (pages : Pages (config g m k.val qs) d) : Tree g m qs
  | retain {d : Probe.Data} {qs : List Cut}
      (ref : m = 4277661567)
      (table : Table g d) (pages : Pages (Packed.Bulk.Return.settings g m qs) d) :
      Tree g m qs
  | divide {i : Label} {v : Bool} {s : Fin 33554432} {qs : List Cut}
      (a : Tree g m (split i v s qs false)) (b : Tree g m (split i v s qs true)) :
      Tree g m qs

end Kernel28.Tally
