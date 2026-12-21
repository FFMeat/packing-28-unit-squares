import Sq28.Fixed

/-! Integer outer approximation to polygon intersection with a union of
closed half-planes. The hull builder is a proposer. Acceptance tests the
directed edges against all of the retained points and rounding cells. -/
namespace Sq28.Discrete

abbrev Poly := List P
abbrev Edge := P × P

@[inline] def gap (h : Wall) (p : P) : Int64 := prod h.d p - h.t
@[inline] def hits (r : Fans) (p : P) : Bool :=
  r.any fun h => decide (h.t ≤ prod h.d p)

def corners (lo hi : P) : Poly := [lo, ⟨hi.x,lo.y⟩, hi, ⟨lo.x,hi.y⟩]

def path (last : P) (a : P) : Poly → List Edge
  | [] => [(a,last)]
  | b :: s => (a,b) :: path last b s

def edges : Poly → List Edge
  | [] => []
  | a :: s => path a a s

def areaFrom (last : P) (a : P) (total : Int64) : Poly → Int64
  | [] => total + cr a last
  | b :: s => areaFrom last b (total + cr a b) s

def twice : Poly → Int64
  | [] => 0
  | a :: s => areaFrom a a 0 s

structure Ratio where
  x : Int64
  y : Int64

/-- a is rejected, b is accepted. Maximize B/A so that the rounded
intersection is as close to a as required by any of the alternatives. -/
@[inline] def improve (a b : P) (best : Ratio) (h : Wall) : Ratio :=
  let y := gap h b
  if y < 0 then best else
  let x := -gap h a
  if dominant best.y x y best.x 0 0 then best else ⟨x,y⟩

def rounded (a b : P) (w : Ratio) : P :=
  let d := w.x+w.y
  ⟨a.x + interpolate w.x (b.x-a.x) d, a.y + interpolate w.x (b.y-a.y) d⟩

def crossCell (r : Fans) (a b : P) : Poly :=
  let p := rounded a b (r.foldl (improve a b) ⟨1,0⟩)
  corners p ⟨p.x+1,p.y+1⟩

def retained (r : Fans) (e : Edge) : Poly :=
  if hits r e.1 then
    if hits r e.2 then [e.1] else e.1 :: crossCell r e.2 e.1
  else if hits r e.2 then crossCell r e.1 e.2 else []

def cloud (s : Poly) (r : Fans) : Poly :=
  (edges s).flatMap (retained r)

def pushTurn (p : P) : Poly → Poly
  | b :: a :: t =>
    if orient a b p ≤ 0 then pushTurn p (a :: t)
    else p :: b :: a :: t
  | t => p :: t

def chain (ps : Poly) : Poly :=
  ((ps.foldl (fun s p => pushTurn p s) []).tail).reverse

def insertWith {α : Type} (le : α → α → Bool) (p : α) : List α → List α
  | [] => [p]
  | q :: t => if le p q then p :: q :: t else q :: insertWith le p t

def ordered {α : Type} (s : List α) (le : α → α → Bool) : List α :=
  s.foldr (insertWith le) []

def hull (ps : Poly) : Poly :=
  let ord := ordered ps fun p q =>
    if p.x == q.x then decide (p.y ≤ q.y) else decide (p.x < q.x)
  chain ord ++ chain ord.reverse

def fence (outer points : Poly) : Bool :=
  (edges outer).all fun e =>
    points.all fun p => decide (0 ≤ orient e.1 e.2 p)

def triangle : Poly → Bool
  | a :: b :: c :: _ => decide (0 < orient a b c)
  | _ => false

/-- Area is a heuristic only. The triangle and fence are verified. -/
def accept (s points q : Poly) : Bool :=
  let before := twice s
  decide (twice q < before - before / 1000) && q.all small && points.all small &&
    triangle q && fence q points

/-- none means no change. some [] certifies emptiness. -/
def clip (s : Poly) (r : Fans) : Option Poly :=
  if s.all (hits r) then none
  else if s.any (hits r) then
    let ps := cloud s r
    let q := hull ps
    if accept s ps q then some q else none
  else some []

end Sq28.Discrete
