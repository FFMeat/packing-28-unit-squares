import Sq28.Global.AllMasks
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

/-! Apply the finite census to the complement of the *actual* label map.
The label map need not respect the order of the tiles. -/
namespace Sq28.Global
open Sq28.Discrete (canonicalMasks enabled)

private theorem four_missing (lab : Fin 28 ↪ Label) :
    ∃ o : Fin 4 ↪o Label, ∀ i, (∃ j, lab j = i) ↔
      ¬(o 0 = i ∨ o 1 = i ∨ o 2 = i ∨ o 3 = i) := by
  let S := (Finset.univ.map lab)ᶜ
  have cnt : S.card = 4 := by
    simp [S,Finset.card_compl,Fintype.card_fin,Label]
  let o := S.orderEmbOfFin cnt
  refine ⟨o, fun i => ?_⟩
  have miss : i ∈ S ↔ o 0 = i ∨ o 1 = i ∨ o 2 = i ∨ o 3 = i := by
    change i ∈ (S : Set Label) ↔ _
    rw [← Finset.range_orderEmbOfFin S cnt]
    constructor
    · rintro ⟨j,hj⟩
      change o j = i at hj
      fin_cases j
      · exact .inl hj
      · exact .inr (.inl hj)
      · exact .inr (.inr (.inl hj))
      · exact .inr (.inr (.inr hj))
    · rintro (h|h|h|h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
      · exact ⟨3,h⟩
  rw [← miss]
  simp [S,Finset.mem_map]

theorem to_canonical (lab : Fin 28 ↪ Label) :
    ∃ k : Sym, ∃ mask ∈ canonicalMasks, ∀ i,
      enabled mask i = true ↔ ∃ j, perm k (lab j) = i := by
  obtain ⟨o,missing⟩ := four_missing lab
  obtain ⟨k,hk⟩ := all_quad (o 0) (o 1) (o 2) (o 3)
    (o.strictMono (by decide : (0:Fin 4) < 1))
    (o.strictMono (by decide : (1:Fin 4) < 2))
    (o.strictMono (by decide : (2:Fin 4) < 3)) (o 3).isLt
  refine ⟨k, _, hk, fun i => ?_⟩
  have eq (x : Label) : perm k x = i ↔ x = perm k i := by
    constructor
    · intro h
      rw [← h,perm_perm]
    · intro h
      rw [h,perm_perm]
  rw [enabled_iff]
  simp only [eq]
  exact (missing _).symm

end Sq28.Global
