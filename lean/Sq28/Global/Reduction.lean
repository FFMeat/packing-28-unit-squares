import Sq28.Global.Rotation

/-! Only the finite exclusion and the refinement result are premises of the
global theorem below. The original board length is preserved throughout. -/
noncomputable section
namespace Sq28.Global
open Sq28.Discrete (canonicalMasks BridgeResult Result refMask)

theorem recover {F : Label → Tile} (h : captured F) (i : Fin 28) :
    ∃ v, Axis (F (idx i)).u v ∧ Near (reference i) (withAxis (F (idx i)) v) := by
  obtain ⟨hi,up,_,_⟩ := match_fields i
  obtain ⟨box,a,cell,ok⟩ := h (idx i) hi
  have xy := inside_center i box
  rw [up] at ok
  suffices axes : ∃ v, Axis (F (idx i)).u v ∧ Aligned (reference i).u v by
    obtain ⟨v,hv,r⟩ := axes
    exact ⟨v,hv,xy.1,xy.2,r⟩
  change ∃ v, Axis (F (idx i)).u v ∧ Aligned (if (Design.ref i).tilted then e else ex) v
  cases ht : (Design.ref i).tilted
  · rw [ht] at ok
    exact bridge_good.upright_axis cell ok
  · rw [ht] at ok
    exact ⟨_,.inl rfl,bridge_good.tilted_axis cell ok⟩

theorem recover_all {L : ℝ} {F : Label → Tile} (place : Placed L refMask F)
    (h : captured F) : ∃ f : Fin 28 → Tile, Packing L f ∧ Matched f := by
  choose v hv near using recover h
  exact ⟨_,reorient (take_active place) hv,near⟩

theorem global_of_results (allCases : ∀ m ∈ canonicalMasks, Result m)
    (refinePass : BridgeResult) : GlobalReduction := by
  intro L hL fit
  obtain ⟨F,place,h⟩ := capture_of_results allCases refinePass hL fit
  exact recover_all place h

end Sq28.Global
