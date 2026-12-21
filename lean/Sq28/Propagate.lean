import Sq28.Cap

/-! Initial boxes and static disjunctions, followed by pair propagation.
Ordering and early exits are scheduling choices only. -/
namespace Sq28.Discrete

structure Source where
  g : Grid
  marks : Marks
  ray : Nat → Ray
  width : Nat → Nat → Int
  own : Z2 → Nat → Nat → Rule
  ban : Z2 → Nat → Rule
  useNearest : Z2 → Z2 → Nat → Nat → Bool
  nearest : Z2 → Z2 → Nat → Nat → Rule

def lineFor (c : Source) (j : Nat) : Line :=
  ⟨narrow (c.ray j).d, Array.ofFn (n := c.g.K) fun a => (c.width a.val j).toInt64,
    Array.ofFn (n := c.g.K) fun a => c.g.incident a.val j⟩

def linesFor (c : Source) : List Line :=
  (List.range (4*c.g.K)).map (lineFor c)

def distSq (m n : Z2) : Int :=
  (m.1-n.1)*(m.1-n.1) + (m.2-n.2)*(m.2-n.2)

def neighbors (ms : Marks) (i : Label) : List Label :=
  let ds := fun j => distSq (ms i) (ms j)
  ordered ((List.finRange 32).filter fun j => i != j && decide (ds j ≤ 128000000000000))
    fun j k => if ds j == ds k then decide (j.val ≤ k.val) else decide (ds j < ds k)

structure Basis where
  initial : Box
  own : List Rule
  peers : List (Label × Rule × List Rule)

def basisFor (c : Source) (i : Label) (a : Nat) : Basis :=
  let m := c.marks i
  let near := (neighbors c.marks i).filter fun j =>
    i != j && decide (distSq m (c.marks j) ≤ 32000000000000)
  ⟨c.g.initial m a, (List.range 4).map (c.own m a),
    near.map fun j =>
      let p := c.marks j
      (j, c.ban p a, ((List.range 4).filter (c.useNearest m p a)).map (c.nearest m p a))⟩

structure Table where
  g : Grid
  lines : List Line
  near : Array (List Label)
  bases : Array (List (Nat × Basis))

def table (c : Source) : Table :=
  ⟨c.g, linesFor c, Array.ofFn (neighbors c.marks), Array.ofFn fun i : Label =>
    (List.range c.g.K).map fun a => (a, basisFor c i a)⟩

def Basis.rules (b : Basis) (active : Active) : List Rule :=
  b.own ++ b.peers.flatMap fun e => if active e.1 then [e.2.1] else e.2.2

def widthOK (w : Int) : Bool :=
  w.toInt64.toInt == w && within w.toInt64 1125899906842624

def lineOK (c : Source) (j : Nat) : Bool :=
  let d := (c.ray j).d
  (narrow d).z == d && normal (narrow d) &&
    (List.range c.g.K).all fun a => widthOK (c.width a j)

def Basis.ok (b : Basis) : Bool :=
  boxOK b.initial && b.own.all (fun r => r.all planeOK) &&
    b.peers.all fun e => e.2.1.all planeOK && e.2.2.all (fun r => r.all planeOK)

def inputOK (c : Source) : Bool :=
  (List.range (4*c.g.K)).all (lineOK c) && (List.finRange 32).all fun i =>
    (List.range c.g.K).all fun a => (basisFor c i a).ok

def packRule (r : Rule) : Fans := r.map packPlane

def onePass (s : Poly) (rs : List Fans) : Option Poly :=
  match rs with
  | [] => none
  | r :: t =>
    match clip s r with
    | none => onePass s t
    | some [] => some []
    | some q => some ((onePass q t).getD q)

def staticClip (rs : List Fans) (s : Poly) : Nat → Poly
  | 0 => s
  | n + 1 =>
    match onePass s rs with
    | none => s
    | some [] => []
    | some q => staticClip rs q n

def startZone (active : Active) (e : Nat × Basis) : Zone :=
  let rs := (e.2.rules active).map packRule
  ⟨e.1, staticClip rs (corners (narrow e.2.initial.lo) (narrow e.2.initial.hi)) 3, rs⟩

def startTile (t : Table) (active : Active) (i : Label) : Tile :=
  (((t.bases[i.val]?).getD []).map (startZone active)).filter fun z => !z.shape.isEmpty

/-- No change is represented by none. After a pair cut or split, reapply
the static rules only to the affected bins. -/
def cutTile (r : Nat → Fans) (n : Nat) : Tile → Option Tile
  | [] => none
  | z :: zs =>
    match clip z.shape (r z.bin) with
    | none => (cutTile r n zs).map (z :: ·)
    | some q =>
      let tail := (cutTile r n zs).getD zs
      let s := if q.isEmpty then [] else staticClip z.fixed q n
      if s.isEmpty then some tail else some ({z with shape := s} :: tail)

structure Rect where
  lo : P
  hi : P

def extend (b : Rect) (p : P) : Rect :=
  ⟨⟨min b.lo.x p.x, min b.lo.y p.y⟩, ⟨max b.hi.x p.x, max b.hi.y p.y⟩⟩

def bbox (t : Tile) : Rect :=
  t.foldl (fun b z => z.shape.foldl extend b) ⟨⟨high,high⟩,⟨-high,-high⟩⟩

def far (u v : Rect) : Bool :=
  decide (v.hi.x+6000000 < u.lo.x ∨ u.hi.x+6000000 < v.lo.x ∨
    v.hi.y+6000000 < u.lo.y ∨ u.hi.y+6000000 < v.lo.y)

structure Owner where
  tile : Tile
  box : Rect
  dirty : Bool

def owner (t : Tile) : Owner := ⟨t, bbox t, true⟩
abbrev Board := Array Owner

def readAt (s : Board) (i : Label) : Owner := s[i.val]?.getD (owner [])

def initialBoard (t : Table) (active : Active) : Board :=
  Array.ofFn fun i : Label => owner (if active i then startTile t active i else [])

def ids (active : Active) : List Label := (List.finRange 32).filter active

def sendTo (active : Active) (j : Label) (src : Rect) (c : Array Fans)
    (s : Board) (i : Label) : Option Board :=
  if i == j || !active i then some s
  else
    let o := readAt s i
    if far o.box src then some s
    else
      match cutTile (fun a => c[a]?.getD []) 1 o.tile with
      | none => some s
      | some [] => none
      | some zs => some (s.setIfInBounds i.val (owner zs))

def visit {α : Type} (f : Board → α → Option Board) (s : Board) : List α → Option Board
  | [] => some s
  | i :: is =>
    match f s i with
    | none => none
    | some u => visit f u is

def broadcast (t : Table) (active : Active) (s : Board) (j : Label) : Option Board :=
  let o := readAt s j
  if active j && o.dirty then
    let c := cap t.g.K t.lines o.tile
    visit (sendTo active j o.box c) (s.setIfInBounds j.val {o with dirty := false})
      (t.near[j.val]?.getD [])
  else some s

def propagate (t : Table) (active : Active) (js : List Label) (s : Board) :
    Nat → Option Board
  | 0 => some s
  | n + 1 =>
    if js.any (fun i => (readAt s i).dirty) then
      match visit (broadcast t active) s js with
      | none => none
      | some u => propagate t active js u n
    else some s

end Sq28.Discrete
