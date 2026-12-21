import Sq28.Upper
import Sq28.Separation

/-! Interface between the global cover and the local contact proof.
Reindex, recenter and choose equivalent axes in the global argument.
The recovered packing must still fit the ORIGINAL side L. -/
namespace Sq28

/-- The first tile is the algebraic reference. The second is a candidate.
The final two conditions use cosine and sine of the signed relative angle. -/
def Near (p a : Tile) : Prop :=
  |a.z.1 - p.z.1| ≤ 1/250 ∧ |a.z.2 - p.z.2| ≤ 1/250 ∧
  0 ≤ dot p.u a.u ∧ |dot (J p.u) a.u| ≤ 1/250

def Matched (F : Fin 28 → Tile) : Prop := ∀ i, Near (reference i) (F i)

/-- The global branch proves this proposition as a theorem. This definition
contains no proof or hypothesis about finite search outcomes. -/
def GlobalReduction : Prop :=
  ∀ L : ℝ, L ≤ side t → Feasible L →
    ∃ F : Fin 28 → Tile, Packing L F ∧ Matched F

/-- Local rigidity at the exact side. -/
def Rigidity : Prop :=
  ∀ F : Fin 28 → Tile, Packing (side t) F → Matched F → F = reference

/-- The four signed normals from each square suffice for separation. -/
def AxisSeparation : Prop :=
  ∀ {a b : Tile}, a.unit → b.unit → Apart a b →
    ∃ n : V, (Axis a.u n ∨ Axis b.u n) ∧ Separates a b n

end Sq28
