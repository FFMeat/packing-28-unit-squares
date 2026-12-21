import Sq28.Global.Reduction

/-! Preserve the actual owner map, even when nearest marks are tied.
This extra information allows simple consequences of the first pass. -/
noncomputable section
namespace Sq28.Global
open Sq28.Discrete (Active Result canonicalMasks enabled refMask)

def Traces (f : Fin 28 → Tile) (lab : Fin 28 ↪ Label) (k : Sym)
    (F : Label → Tile) : Prop :=
  (∀ i, refMask i = true ↔ ∃ j, perm k (lab j) = i) ∧
  ∀ j, let tile := F (perm k (lab j))
       tile.z = mirror k (f j).z ∧ Axis (mirror k (f j).u) tile.u

private theorem extend_placed {L : ℝ} {f : Fin 28 → Tile} {lab : Fin 28 → Label}
    {A : Active} (pack : Packing L f) (asgn : Assigned f lab)
    (orient : ∀ j, first (f j).u) (ran : ∀ i, A i = true ↔ ∃ j, lab j = i) :
    ∃ F, Placed L A F ∧ ∀ j, F (lab j) = f j := by
  let F := Function.extend lab f (fun _ => f 0)
  have eq (j) : F (lab j) = f j := (injection pack asgn).extend_apply _ _ _
  have localFacts (i) (hi : A i = true) :
      (F i).unit ∧ (F i).fits L ∧ first (F i).u ∧ Owns (F i) i := by
    obtain ⟨j,rfl⟩ := (ran i).mp hi
    rw [eq]
    exact ⟨(pack.1 j).1,(pack.1 j).2,orient j,asgn j⟩
  refine ⟨F,⟨fun i hi => (localFacts i hi).1,fun i hi => (localFacts i hi).2.1,
    fun i hi => (localFacts i hi).2.2.1,fun i hi => (localFacts i hi).2.2.2,?_⟩,eq⟩
  intro i j hi hj ne
  obtain ⟨a,rfl⟩ := (ran i).mp hi
  obtain ⟨b,rfl⟩ := (ran j).mp hj
  rw [eq,eq]
  exact pack.2 a b (fun e => ne (congrArg lab e))

theorem trace_owners (allCases : ∀ m ∈ canonicalMasks, Result m)
    {L : ℝ} (hL : L ≤ board) {f : Fin 28 → Tile} (pack : Packing L f)
    {lab : Fin 28 ↪ Label} (assigned : Assigned f lab) :
    ∃ k F, Placed L refMask F ∧ coarseBox F ∧ Traces f lab k F := by
  obtain ⟨k,m,hm,ran⟩ := to_canonical lab
  choose u axes firsts using fun i => first_axis (reflected k (f i)).u
  have p := reorient (mirror_packing k pack) axes
  obtain ⟨F,h,eq⟩ := extend_placed (lab := fun j => perm k (lab j)) p
    (fun j => reorient_owns (mirror_owns k (assigned j)) (axes j)) firsts ran
  obtain ⟨g,hg,cls⟩ := allCases m hm
  obtain ⟨x,hx,pos,_⟩ := h.realize (main_good hg) hL
  obtain ⟨bits,boxes⟩ := cls x hx
  have em : enabled m = refMask := by
    funext i
    exact eq_of_beq (List.all_eq_true.mp bits i (List.mem_finRange i))
  rw [em] at h boxes ran
  refine ⟨k,F,h,?_,ran,?_⟩
  · intro i hi
    rw [← pos i]
    exact boxes i hi
  · intro j
    dsimp only
    rw [eq j]
    exact ⟨rfl,axes j⟩

end Sq28.Global
