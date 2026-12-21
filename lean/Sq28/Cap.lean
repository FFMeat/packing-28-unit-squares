import Sq28.Clip

/-! F and G are one-sided lower bounds on a source tile's center
projection plus its bin width. The high initial value is always a valid relaxation. -/
namespace Sq28.Discrete

structure Zone where
  bin : Nat
  shape : Poly
  fixed : List Fans

abbrev Tile := List Zone

structure Line where
  d : P
  widths : Array Int64
  owned : Array Bool

@[inline] def Line.w (l : Line) (a : Nat) : Int64 := l.widths[a]?.getD 0
@[inline] def Line.inc (l : Line) (a : Nat) : Bool := l.owned[a]?.getD false

/-- Starting below a very large coordinate would just weaken a lower
bound. Missing source incidence is tracked separately. -/
def high : Int64 := 18014398509481984

def minFrom (d : P) (m : Int64) : Poly → Int64
  | [] => m
  | p :: s => minFrom d (min m (prod d p)) s

@[inline] def minDot (d : P) (s : Poly) : Int64 := minFrom d high s

structure Bounds where
  free : Int64
  owned : Int64
  seen : Bool

@[inline] def gather (l : Line) (b : Bounds) (z : Zone) : Bounds :=
  let h := minDot l.d z.shape + l.w z.bin
  let f := min b.free h
  if l.inc z.bin then ⟨f, min b.owned h, true⟩ else ⟨f, b.owned, b.seen⟩

def bounds (l : Line) (src : Tile) : Bounds :=
  src.foldl (gather l) ⟨high,high,false⟩

/-- In the indicated cone, a hit on v implies a hit on u or w. -/
@[inline] def redundant (u v w : Wall) : Bool :=
  let z := cr u.d w.d
  let x := cr v.d w.d
  let y := cr u.d v.d
  decide (0 < z ∧ 0 ≤ x ∧ 0 ≤ y) && dominant v.t z u.t x w.t y

def pushWall (w : Wall) : Fans → Fans
  | v :: u :: s =>
    if redundant u v w then pushWall w (u :: s)
    else w :: v :: u :: s
  | s => w :: s

abbrev Barrier := List (Line × Bounds)

def barrier (lines : List Line) (src : Tile) : Barrier :=
  lines.map fun l => (l, bounds l src)

def emit (a : Nat) (r : Fans) (e : Line × Bounds) : Fans :=
  let l := e.1
  let b := e.2
  if l.inc a then pushWall ⟨l.d, b.free + l.w a⟩ r
  else if b.seen then pushWall ⟨l.d, b.owned + l.w a⟩ r
  else r

def exits (b : Barrier) (a : Nat) : Fans :=
  b.foldl (emit a) []

def cap (k : Nat) (lines : List Line) (src : Tile) : Array Fans :=
  let b := barrier lines src
  Array.ofFn (n := k) fun a => exits b a.val

end Sq28.Discrete
