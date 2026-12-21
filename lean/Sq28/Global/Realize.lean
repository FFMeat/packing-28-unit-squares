import Sq28.Global.Nearest
import Sq28.Global.Pairs
import Sq28.Global.Configuration

/-! Connect the original packing problem to the semantics consumed by the
finite checker. Only real geometric facts are used here. -/
noncomputable section
namespace Sq28.Global
open Sq28.Discrete (Active Grid Pose Realized Static)

namespace Placed
variable {L : ℝ} {A : Active} {F : Label → Tile} (h : Placed L A F)
include h

theorem subset {B : Active} (sub : ∀ i, B i = true → A i = true) : Placed L B F :=
  ⟨fun i hi => h.unit i (sub i hi),fun i hi => h.fits i (sub i hi),
   fun i hi => h.orient i (sub i hi),fun i hi => h.owns i (sub i hi),
   fun i j hi hj => h.apart i j (sub i hi) (sub j hj)⟩

theorem constraints {g : Grid} (G : Good g) (hL : L ≤ board)
    {i : Label} (hi : A i = true) {a : ℕ} (c : InCell g a (F i).u) :
    Static g Discrete.marks A i ⟨a,center (F i)⟩ := by
  have hu := h.unit i hi
  have own := h.owns i hi
  refine ⟨c.bin,G.initial hu (h.fits i hi) hL (h.orient i hi) c own,?_,?_⟩
  · intro k hk
    rw [marker_table]
    exact G.own c hk own.1
  · intro j ne
    simp only [marker_table]
    constructor
    · intro hj
      have inner := own_inner (h.unit j hj) (h.owns j hj).1
      have outside : ¬(F i).inner (physical j) := fun hi' => h.apart i j hi hj ne _ hi' inner
      exact G.ban c (outside_radius hu outside)
    · intro _ k hk use
      exact G.nearest c hk (own.2 j) use

theorem realize {g : Grid} (G : Good g) (hL : L ≤ board) :
    ∃ p, Realized g Discrete.marks A p ∧
      (∀ i, (p i).z = center (F i)) ∧
      ∀ i, A i = true → InCell g (p i).bin (F i).u := by
  have ex (i : Label) : ∃ a, A i = true → InCell g a (F i).u := by
    by_cases hi : A i = true
    · obtain ⟨a,ha⟩ := G.cover_bin (h.unit i hi) (h.orient i hi)
      exact ⟨a,fun _ => ha⟩
    · exact ⟨0,fun h' => False.elim (hi h')⟩
  choose a ha using ex
  refine ⟨fun i => ⟨a i,center (F i)⟩,⟨?_,?_⟩,fun _ => rfl,ha⟩
  · exact fun i hi => h.constraints G hL hi (ha i hi)
  · exact fun i j hi hj ne => G.pair (ha i hi) (ha j hj) (h.unit i hi) (h.unit j hj)
      (h.apart i j hi hj ne)

end Placed

theorem real_to_discrete {L : ℝ} (h : Feasible L) (hL : L ≤ board) :
    ∃ mask ∈ Discrete.canonicalMasks, ∃ F,
      Placed L (Discrete.enabled mask) F ∧
      ∀ g : Grid, Good g → ∃ p, Realized g Discrete.marks (Discrete.enabled mask) p ∧
        (∀ i, (p i).z = center (F i)) ∧
        ∀ i, Discrete.enabled mask i = true → InCell g (p i).bin (F i).u := by
  obtain ⟨m,hm,F,hF⟩ := normalize h hL
  exact ⟨m,hm,F,hF,fun _ G => hF.realize G hL⟩

end Sq28.Global
