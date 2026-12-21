import Sq28.Linear

/-! The 28-tile construction in four sectors. The integer linear forms
represent twice the coordinates along the two available orthogonal frames. -/
namespace Sq28

structure Design where
  x : Lin
  y : Lin
  a : Lin
  b : Lin
  tilted : Bool
  deriving Repr

namespace Design

def upright (i j : ℤ) : Design :=
  ⟨⟨2*i-1,-2,0,0,0,0⟩, ⟨2*j-1,-2,0,0,0,0⟩,
   ⟨-3,0,2*i-3,2*j-2,0,0⟩, ⟨0,0,2*j-1,1-2*i,2,0⟩, false⟩

def inclined (i j : ℤ) : Design :=
  ⟨⟨0,-2,2*i+3,3-2*j,0,0⟩, ⟨0,0,2*j+1,2*i+1,0,-2⟩,
   ⟨2*i+2,0,-2,1,0,0⟩, ⟨2*j+2,0,-2,1,0,0⟩, true⟩

def turn (v : Design) : Design := ⟨-v.y,v.x,-v.b,v.a,v.tilted⟩

def seed (k : ℕ) : Design :=
  match k with
  | 0 => upright 0 0
  | 1 => upright 1 0
  | 2 => upright 2 0
  | 3 => upright 0 1
  | 4 => inclined (-1) 0
  | 5 => inclined (-2) 0
  | _ => inclined (-1) 1

def ref (i : Fin 28) : Design :=
  let b := seed (i.val % 7)
  match i.val / 7 with
  | 0 => b
  | 1 => b.turn
  | 2 => b.turn.turn
  | _ => b.turn.turn.turn

def wx (p : Design) := if p.tilted then Lin.span else Lin.const 1
def wa (p : Design) := if p.tilted then Lin.const 1 else Lin.span

noncomputable def tile (p : Design) : Tile :=
  ⟨(p.x.val/2,p.y.val/2),if p.tilted then e else ex⟩

def coherent (p : Design) : Prop :=
  p.a.val = 2*dot e p.tile.z ∧ p.b.val = 2*dot (J e) p.tile.z

theorem unit (p : Design) : p.tile.unit := by
  cases h : p.tilted
  · simpa [tile,Tile.unit,h] using ex_unit
  · simpa [tile,Tile.unit,h] using e_unit

theorem upright_ok (i j : ℤ) : (upright i j).coherent := by
  unfold coherent
  simp [tile,upright,Lin.val,e,J,dot,drift]
  constructor
  · linear_combination parameter_sum
  · ring

theorem inclined_point (i j : ℤ) :
    (inclined i j).tile.z = ((i:ℝ)+1/2-q) • e + ((j:ℝ)+1/2-q) • J e := by
  ext
  · simp [tile,inclined,Lin.val,e,J]
    linear_combination -parameter_A
  · simp [tile,inclined,Lin.val,e,J,shift]
    ring

theorem inclined_ok (i j : ℤ) : (inclined i j).coherent := by
  unfold coherent
  rw [inclined_point]
  simp only [dot_add,dot_smul,dot_J_left,dot_J_right,dot_JJ,e_unit]
  simp [inclined,Lin.val,q]
  constructor <;> ring

theorem turn_point (p : Design) : p.turn.tile.z = J p.tile.z := by
  ext <;> simp [turn,tile,J,neg_div]

theorem turn_ok (p : Design) (h : p.coherent) : p.turn.coherent := by
  unfold coherent
  rw [turn_point]
  change (-p.b).val = _ ∧ p.a.val = _
  rw [Lin.val_neg,h.2,h.1,dot_JJ,dot_J]; constructor <;> ring

theorem seed_ok (k : ℕ) : (seed k).coherent := by
  unfold seed
  split
  · exact upright_ok 0 0
  · exact upright_ok 1 0
  · exact upright_ok 2 0
  · exact upright_ok 0 1
  · exact inclined_ok (-1) 0
  · exact inclined_ok (-2) 0
  · exact inclined_ok (-1) 1

theorem ref_ok (i : Fin 28) : (ref i).coherent := by
  have h := seed_ok (i.val % 7)
  unfold ref
  dsimp only
  split
  · exact h
  · exact turn_ok _ h
  · exact turn_ok _ (turn_ok _ h)
  · exact turn_ok _ (turn_ok _ (turn_ok _ h))

theorem widths (p : Design) :
    p.wx.val = 2*width p.tile.u ex ∧ p.wx.val = 2*width p.tile.u ey ∧
    p.wa.val = 2*width p.tile.u e ∧ p.wa.val = 2*width p.tile.u (J e) := by
  cases h : p.tilted
  · simp [tile,wx,wa,h,width,e,ex,ey,J,dot,abs_of_pos c_pos,abs_of_pos s_pos]
    constructor <;> ring
  · simp only [tile,wx,wa,h,ite_true,Lin.val_span,Lin.val_const,
      width,dot_JJ,e_unit,dot_J_right,dot_J_left]
    simp [e,ex,ey,J,dot,abs_of_pos c_pos,abs_of_pos s_pos]
    constructor <;> ring

end Design

noncomputable def reference (i : Fin 28) := (Design.ref i).tile
end Sq28
