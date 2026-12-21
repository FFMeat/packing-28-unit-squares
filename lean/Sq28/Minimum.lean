import Sq28.Interface
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-! Interface for the final proof. The original container is centered,
and concentric enlargement preserves every tile as given. -/
namespace Sq28

noncomputable def s28 : ℝ := sInf {L : ℝ | Feasible L}

theorem packing_mono {L D : ℝ} {F : Fin 28 → Tile} (h : Packing L F) (hLD : L ≤ D) :
    Packing D F := by
  refine ⟨fun i => ⟨(h.1 i).1,?_⟩,h.2⟩
  intro p hp
  obtain ⟨x,y⟩ := (h.1 i).2 p hp
  exact ⟨by linarith,by linarith⟩

theorem reference_corner : (reference 0).closed (-side t/2,-side t/2) := by
  change (Design.upright 0 0).tile.closed _
  refine ⟨-1/2,-1/2,by norm_num,by norm_num,?_⟩
  ext <;> simp [Tile.point, Design.tile, Design.upright, Lin.val, A, ex, J] <;> ring

theorem reference_minimal {L : ℝ} (h : Packing L reference) : side t ≤ L := by
  have hx := ((h.1 0).2 _ reference_corner).1
  change |(-side t/2)| ≤ L/2 at hx
  linarith [neg_le_abs (-side t/2)]

theorem least_of_reductions (hg : GlobalReduction) (hr : Rigidity) :
    IsLeast {L : ℝ | Feasible L} (side t) := by
  refine ⟨upper_bound,?_⟩
  intro L h
  by_cases hL : L ≤ side t
  · obtain ⟨F,hF,hm⟩ := hg L hL h
    have he := hr F (packing_mono hF hL) hm
    rw [he] at hF
    exact reference_minimal hF
  · exact le_of_not_ge hL

theorem optimum_of_reductions (hg : GlobalReduction) (hr : Rigidity) :
    s28 = side t := (least_of_reductions hg hr).csInf_eq

end Sq28
