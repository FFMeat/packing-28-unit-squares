import Sq28.DualData
import Sq28.Minimum
import Mathlib.Data.Finset.Max

/-! A packing at the specified side in the certified neighborhood
coincides with the reference, component by component. -/
namespace Sq28
open Combination

theorem max_error {L : ℝ} {F : TileId → Tile} (hf : Packing L F) (hm : Matched F) :
    ∃ (h : ℝ) (i : TileId) (j : Component),
      (∀ k, Close h (reference k) (F k)) ∧ |readCoord (reference i) (F i) j| = h := by
  let error (k : TileId × Component) :=
    |readCoord (reference k.1) (F k.1) k.2|
  obtain ⟨⟨i,j⟩,_,hmax⟩ := Finset.exists_max_image Finset.univ error Finset.univ_nonempty
  let h := error (i,j)
  have hn : 0 ≤ h := abs_nonneg _
  have hsmall : h ≤ 1/250 := by
    obtain ⟨x,y,_,w⟩ := hm i
    change |readCoord (reference i) (F i) j| ≤ _
    unfold readCoord
    split_ifs
    · exact x
    · exact y
    · exact w
  have hc (k : TileId) : Close h (reference k) (F k) := by
    have hx : error (k,0) ≤ h := hmax _ (Finset.mem_univ _)
    have hy : error (k,1) ≤ h := hmax _ (Finset.mem_univ _)
    have hw : error (k,2) ≤ h := hmax _ (Finset.mem_univ _)
    exact ⟨hn,hsmall,(packing_reference.1 k).1,(hf.1 k).1,
      hx,hy,(hm k).2.2.1,hw⟩
  exact ⟨h,i,j,hc,rfl⟩

theorem local_rigidity : Rigidity := by
  intro F hf hm
  obtain ⟨h,i,j,hc,eq⟩ := max_error hf hm
  have hz : h = 0 := force_zero checked_signed hf hc eq
  rw [hz] at hc
  funext k
  exact (hc k).same_of_zero

theorem least_of_global (hg : GlobalReduction) : IsLeast {L : ℝ | Feasible L} (side t) :=
  least_of_reductions hg local_rigidity

theorem s28_of_global (hg : GlobalReduction) : s28 = side t :=
  optimum_of_reductions hg local_rigidity

end Sq28
