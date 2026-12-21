import Sq28.Residual

/-! Integer coordinates of contact vertices and the eight signed axes.
Each coordinate of a Design represents twice the actual projection. -/
namespace Sq28
namespace Design

def plus (p r : Design) : Design :=
  ⟨p.x+r.x,p.y+r.y,p.a+r.a,p.b+r.b,p.tilted⟩

theorem plus_ok {p r : Design} (hp : p.coherent) (hr : r.coherent) :
    (p.plus r).coherent := by
  have h : (p.plus r).tile.z = p.tile.z + r.tile.z := by
    ext <;> simp [tile,plus] <;> ring
  unfold coherent
  rw [h,dot_add,dot_add]
  change (p.a+r.a).val = _ ∧ (p.b+r.b).val = _
  rw [Lin.val_add,Lin.val_add,hp.1,hp.2,hr.1,hr.2]
  constructor <;> ring

def shift0 (tilt : Bool) : Design :=
  if tilt then
    ⟨⟨0,0,1,-1,0,0⟩,Lin.span,Lin.const 1,Lin.const 1,true⟩
  else
    ⟨Lin.const 1,Lin.const 1,Lin.span,⟨0,0,1,-1,0,0⟩,false⟩

theorem shift0_ok (tilt : Bool) : (shift0 tilt).coherent := by
  cases tilt
  · simp [coherent,shift0,tile,Lin.val,Lin.const,Lin.span,dot,e,J]
    constructor <;> ring
  · simp [coherent,shift0,tile,Lin.val,Lin.const,Lin.span,dot,e,J]
    constructor <;> linarith only [cs_unit]

def corner (p : Design) (k : Fin 4) : Design :=
  let r := shift0 p.tilted
  p.plus (match k.val with
    | 0 => r
    | 1 => r.turn
    | 2 => r.turn.turn
    | _ => r.turn.turn.turn)

theorem corner_ok {p : Design} (hp : p.coherent) (k : Fin 4) : (p.corner k).coherent := by
  have h := shift0_ok p.tilted
  apply plus_ok hp
  split
  · exact h
  · exact turn_ok _ h
  · exact turn_ok _ (turn_ok _ h)
  · exact turn_ok _ (turn_ok _ (turn_ok _ h))

def member (x p : Design) : Bool :=
  if p.tilted then Lin.absOK (Lin.const 1) (x.a-p.a) && Lin.absOK (Lin.const 1) (x.b-p.b)
  else Lin.absOK (Lin.const 1) (x.x-p.x) && Lin.absOK (Lin.const 1) (x.y-p.y)

theorem member_ok {x p : Design} (hx : x.coherent) (hp : p.coherent)
    (h : x.member p = true) : p.tile.closed x.tile.z := by
  rw [closed_proj p.unit]
  unfold member at h
  split at h
  next hh =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
    have u' := Lin.abs_sound u
    have v' := Lin.abs_sound v
    rw [Lin.val_const,Lin.val_sub,hx.1,hp.1,← mul_sub,abs_mul] at u'
    rw [Lin.val_const,Lin.val_sub,hx.2,hp.2,← mul_sub,abs_mul] at v'
    have eq : p.tile.u = e := by simp [tile,hh]
    rw [eq,dot_sub,dot_sub]
    norm_num at u' v'
    constructor <;> linarith
  next hh =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
    have u' := Lin.abs_sound u
    have v' := Lin.abs_sound v
    simp only [Lin.val_const,Lin.val_sub,Int.cast_one] at u' v'
    have he : p.tile.u = ex := by simp [tile,hh]
    rw [he,ex_dot,show J ex = ey by ext <;> simp [J,ex,ey],ey_dot]
    change |x.x.val/2-p.x.val/2| ≤ 1/2 ∧ |x.y.val/2-p.y.val/2| ≤ 1/2
    rw [← sub_div,← sub_div,abs_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    constructor <;> linarith

end Design

inductive Dir where
  | X | Y | NX | NY | U | W | NU | NW
  deriving DecidableEq, Repr

namespace Dir
open Design
noncomputable def vec : Dir → V
  | X => ex
  | Y => ey
  | NX => -ex
  | NY => -ey
  | U => e
  | W => J e
  | NU => -e
  | NW => -J e

def proj (p : Design) : Dir → Lin
  | X => p.x
  | Y => p.y
  | NX => -p.x
  | NY => -p.y
  | U => p.a
  | W => p.b
  | NU => -p.a
  | NW => -p.b

def turn : Dir → Dir
  | X => Y
  | Y => NX
  | NX => NY
  | NY => X
  | U => W
  | W => NU
  | NU => NW
  | NW => U

def straight : Dir → Bool
  | X | Y | NX | NY => true
  | _ => false

def extent (p : Design) (d : Dir) : Lin := if d.straight then p.wx else p.wa

def owners (p : Design) : List Dir :=
  if p.tilted then [U,W,NU,NW] else [X,Y,NX,NY]

theorem turn_vec (d : Dir) : d.turn.vec = J d.vec := by
  have hx : J ex = ey := by ext <;> simp [ex,ey,J]
  have hy : J ey = -ex := by ext <;> simp [ex,ey,J]
  cases d <;> simp [turn,vec,hx,hy]

theorem projection {p : Design} (h : p.coherent) (d : Dir) :
    (d.proj p).val = 2*dot d.vec p.tile.z := by
  cases d <;> simp [vec,proj,h.1,h.2,tile] <;> ring

theorem extent_ok (p : Design) (d : Dir) : (d.extent p).val = 2*width p.tile.u d.vec := by
  obtain ⟨hx,hy,ha,hb⟩ := p.widths
  cases d <;> simp [extent,straight,vec,width_neg,hx,ha] <;> linarith

theorem straight_axis {d : Dir} (h : d.straight = true) : Axis ex d.vec := by
  have hx : J ex = ey := by ext <;> simp [ex,ey,J]
  cases d <;> simp [straight] at h <;> simp [Axis,vec,hx]

theorem covers {p : Design} {m : V} (hm : Axis p.tile.u m) :
    ∃ d ∈ owners p, d.vec = m := by
  have hx : J ex = ey := by ext <;> simp [ex,ey,J]
  cases h : p.tilted
  · simp [tile,h,Axis,hx] at hm
    rcases hm with rfl|rfl|rfl|rfl
    · exact ⟨X,by simp [owners,h],rfl⟩
    · exact ⟨NX,by simp [owners,h],rfl⟩
    · exact ⟨Y,by simp [owners,h],rfl⟩
    · exact ⟨NY,by simp [owners,h],rfl⟩
  · simp [tile,h,Axis] at hm
    rcases hm with rfl|rfl|rfl|rfl
    · exact ⟨U,by simp [owners,h],rfl⟩
    · exact ⟨NU,by simp [owners,h],rfl⟩
    · exact ⟨W,by simp [owners,h],rfl⟩
    · exact ⟨NW,by simp [owners,h],rfl⟩

end Dir
end Sq28
