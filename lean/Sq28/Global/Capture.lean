import Sq28.Global.Realize

/-! The first finite pass selects the reference label set. The second starts
again with all orientations, keeping only the center bounds. -/
noncomputable section
namespace Sq28.Global
open Sq28.Discrete (Grid Pose Result BridgeResult canonicalMasks enabled refPos refMask
  upright bridge around)

def coarseBox (F : Label → Tile) : Prop :=
  ∀ i, refMask i = true → (around (refPos i) 1749996).Has (center (F i))

def captured (F : Label → Tile) : Prop :=
  ∀ i, refMask i = true → (around (refPos i) 7996).Has (center (F i)) ∧
    ∃ a, InCell bridge a (F i).u ∧ bridge.angleOK (upright i) a = true

theorem square_board : side t ≤ board := by
  unfold board
  linarith only [side_bounds.2]

theorem first_pass {L : ℝ} (hL : L ≤ board) {mask : ℕ} {F : Label → Tile}
    (h : Placed L (enabled mask) F) (result : Result mask) :
    Placed L refMask F ∧ coarseBox F := by
  obtain ⟨g,hg,cls⟩ := result
  obtain ⟨p,hp,eq,_⟩ := h.realize (main_good hg) hL
  obtain ⟨flags,boxes⟩ := cls p hp
  have e : enabled mask = refMask := by
    funext i
    exact eq_of_beq (List.all_eq_true.mp flags i (List.mem_finRange i))
  rw [e] at h boxes
  refine ⟨h,fun i hi => ?_⟩
  rw [← eq i]
  exact boxes i hi

theorem second_pass {L : ℝ} (hL : L ≤ board) {F : Label → Tile}
    (h : Placed L refMask F) (box : coarseBox F) (refinePass : BridgeResult) : captured F := by
  obtain ⟨p,hp,eq,angleIn⟩ := h.realize bridge_good hL
  have start : Discrete.InBoxes refPos refMask p 1750004 := by
    intro i hi
    have b := box i hi
    rw [eq]
    simp only [around,Discrete.Box.Has,Int.cast_sub,Int.cast_add,Int.cast_ofNat] at b ⊢
    exact ⟨by linarith only [b.1],by linarith only [b.2.1],
      by linarith only [b.2.2.1],by linarith only [b.2.2.2]⟩
  obtain ⟨fine,ag⟩ := refinePass p hp start
  intro i hi
  refine ⟨?_,_,angleIn i hi,ag i hi⟩
  rw [← eq i]
  exact fine i hi

theorem capture_of_results (allCases : ∀ m ∈ canonicalMasks, Result m)
    (refinePass : BridgeResult) {L : ℝ} (hL : L ≤ side t) (fit : Feasible L) :
    ∃ F, Placed L refMask F ∧ captured F := by
  have boardBound := hL.trans square_board
  obtain ⟨m,hm,F,h⟩ := normalize fit boardBound
  obtain ⟨h',bx⟩ := first_pass boardBound h (allCases m hm)
  exact ⟨F,h',second_pass boardBound h' bx refinePass⟩

end Sq28.Global
