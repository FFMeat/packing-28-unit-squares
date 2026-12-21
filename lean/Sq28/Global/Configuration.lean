import Sq28.Global.Mirror

/-! Replace the arbitrary tile indices by canonical markers, and choose first
quadrant axes. Data at unused labels are never consulted by the hypotheses. -/
noncomputable section
namespace Sq28.Global
open Sq28.Discrete (Active canonicalMasks enabled)

structure Placed (L : ℝ) (A : Active) (F : Label → Tile) : Prop where
  unit : ∀ i, A i = true → (F i).unit
  fits : ∀ i, A i = true → (F i).fits L
  orient : ∀ i, A i = true → first (F i).u
  owns : ∀ i, A i = true → Owns (F i) i
  apart : ∀ i j, A i = true → A j = true → i ≠ j → Apart (F i) (F j)

theorem relabel {L : ℝ} {f : Fin 28 → Tile} {lab : Fin 28 → Label} {A : Active}
    (h : Packing L f) (ha : Assigned f lab) (hf : ∀ i, first (f i).u)
    (ran : ∀ i, A i = true ↔ ∃ j, lab j = i) : ∃ F, Placed L A F := by
  let F := Function.extend lab f (fun _ => f 0)
  have eq (i : Fin 28) : F (lab i) = f i :=
    (injection h ha).extend_apply _ _ _
  refine ⟨F, ?_,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,rfl⟩ := (ran i).mp hi
    rw [eq]
    exact (h.1 j).1
  · intro i hi
    obtain ⟨j,rfl⟩ := (ran i).mp hi
    rw [eq]
    exact (h.1 j).2
  · intro i hi
    obtain ⟨j,rfl⟩ := (ran i).mp hi
    rw [eq]
    exact hf j
  · intro i hi
    obtain ⟨j,rfl⟩ := (ran i).mp hi
    rw [eq]
    exact ha j
  · intro i j hi hj hne
    obtain ⟨r,rfl⟩ := (ran i).mp hi
    obtain ⟨s,rfl⟩ := (ran j).mp hj
    rw [eq,eq]
    exact h.2 r s (fun e => hne (congrArg lab e))

theorem normalize {L : ℝ} (h : Feasible L) (hL : L ≤ board) :
    ∃ mask ∈ canonicalMasks, ∃ F, Placed L (enabled mask) F := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨lab,ha⟩ := label_all hf hL
  obtain ⟨k,m,hm,ran⟩ := to_canonical lab
  have hp := mirror_packing k hf
  choose u hu firsts using fun i => first_axis (reflected k (f i)).u
  refine ⟨m,hm,relabel (lab := fun i => perm k (lab i))
    (reorient hp hu) ?_ firsts ran⟩
  exact fun i => reorient_owns (mirror_owns k (ha i)) (hu i)

end Sq28.Global
