import Sq28.Global.Owners
import Sq28.Minimum

/-! The minimum theorem is existential. Keeping the owner map upgrades
its proof to a classification of every packing at the optimal side. -/
noncomputable section
namespace Sq28.Global
open Sq28.Discrete (canonicalMasks Result BridgeResult)

def Corresponds (f g : Fin 28 → Tile) : Prop :=
  ∃ k : Sym, ∃ σ : Fin 28 ≃ Fin 28, ∀ i,
    mirror k (f (σ i)).z = (g i).z ∧ Axis (mirror k (f (σ i)).u) (g i).u

def SamePacking (f : Fin 28 → Tile) : Prop := Corresponds f reference

theorem axis_trans {u v w : V} (a : Axis u v) (b : Axis v w) : Axis u w := by
  rcases a with rfl|rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl|rfl <;> simp [Axis]

theorem match_packing (allCases : ∀ m ∈ canonicalMasks, Result m)
    (refinePass : BridgeResult) {L : ℝ} (hL : L ≤ board)
    {f : Fin 28 → Tile} (pack : Packing L f) :
    ∃ g : Fin 28 → Tile, Packing L g ∧ Matched g ∧ Corresponds f g := by
  obtain ⟨lab,h⟩ := label_all pack hL
  obtain ⟨k,F,p,b,ran,eq⟩ := trace_owners allCases hL pack (lab:=lab) h
  have cap := second_pass hL p b refinePass
  choose u axis near using recover cap
  let g : Fin 28 → Tile := fun i => withAxis (F (idx i)) (u i)
  choose σ hs using fun i => (ran (idx i)).mp (match_fields i).1
  have inj : Function.Injective σ := by
    intro i j eq'
    apply idx_inj
    rw [← hs i,← hs j,eq']
  let permTiles := Equiv.ofBijective σ ⟨inj,Finite.surjective_of_injective inj⟩
  refine ⟨g,reorient (take_active p) axis,near,k,permTiles,fun i => ?_⟩
  have step := eq (σ i)
  dsimp only at step
  rw [hs] at step
  exact ⟨step.1.symm,axis_trans step.2 (axis i)⟩

theorem unique_at_optimum (allCases : ∀ m ∈ canonicalMasks, Result m)
    (refinePass : BridgeResult) (rigid : Rigidity)
    {f : Fin 28 → Tile} (pack : Packing (side t) f) : SamePacking f := by
  obtain ⟨g,hg,near,frame⟩ := match_packing allCases refinePass square_board pack
  rw [rigid g hg near] at frame
  exact frame

end Sq28.Global
