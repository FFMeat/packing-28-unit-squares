import Sq28.Propagate

/-! Finite verification tree. Budget exhaustion returns failure. Both
children include the splitting line. -/
namespace Sq28.Discrete

def inBox (b : Box) (p : Z2) : Bool :=
  decide (b.lo.1 ≤ p.1 ∧ p.1 ≤ b.hi.1 ∧ b.lo.2 ≤ p.2 ∧ p.2 ≤ b.hi.2)

def confined (s : Board) (active : Active) (ref : Marks) (r : Int) : Bool :=
  (ids active).all fun i => (readAt s i).tile.all fun z =>
    z.shape.all (fun v => inBox (around (ref i) r) v.z)

def angles (g : Grid) (s : Board) (active up : Active) : Bool :=
  (ids active).all fun i => (readAt s i).tile.all fun z => g.angleOK (up i) z.bin

structure Split where
  i : Label
  h : Plane
  weight : Int
  divisor : Int

def prefer (method : Bool) (t : Tile) (i : Label) (best : Split) (d : Z2) : Split :=
  let h := t.foldl (fun (u : Int × Int × Int) z =>
    let v := z.shape.foldl (fun (k : Int × Int) p =>
      let x := ip d p.z
      (min k.1 x, max k.2 x)) (high.toInt, -high.toInt)
    (min u.1 v.1, max u.2.1 v.2, u.2.2 + (v.2-v.1))) (high.toInt,-high.toInt,0)
  let span := h.2.1-h.1
  if span < 100 then best else
  let count := Int.ofNat t.length
  let v := if method then 6*span*count - 5*h.2.2 else span
  let divisor := if method then count*count*ip d d else 1
  if best.weight*divisor < v*v*best.divisor then
    ⟨i, ⟨d, (h.1+h.2.1).tdiv 2⟩, v*v, divisor⟩
  else best

def suggest (method : Bool) (s : Board) (js : List Label) : Split :=
  let axes := if method then [(1,0),(0,1),(1,1),(1,-1)] else [(1,0),(0,1)]
  js.foldl (fun best i => axes.foldl (prefer method (readAt s i).tile i) best)
    ⟨0,⟨(0,0),0⟩,0,1⟩

def reversePlane (h : Plane) : Plane := ⟨(-h.d.1,-h.d.2),-h.t⟩

def intersectTile (t : Tile) (h : Plane) (n : Nat) : Tile :=
  if planeOK h then (cutTile (fun _ => [packPlane h]) n t).getD t else t

def child (s : Board) (i : Label) (h : Plane) : Board :=
  let u := s.map fun o => {o with dirty := false}
  u.setIfInBounds i.val (owner (intersectTile (readAt s i).tile h 2))

structure Schedule where
  method : Bool
  rounds : Nat
  limit : Nat

/-- On success return the unspent node budget. -/
def search (t : Table) (active : Active) (ref : Marks) (capture : Bool)
    (plan : Schedule) (js : List Label) (s : Board) (budget : Nat) :
    Nat → Option Nat
  | 0 => none
  | depth + 1 =>
    if budget == 0 then none
    else if js.any (fun i => active i && (readAt s i).tile.isEmpty) then some (budget-1)
    else
      match propagate t active js s plan.rounds with
      | none => some (budget-1)
      | some u =>
        if capture && confined u active ref 1749996 then some (budget-1)
        else
          let z := suggest plan.method u js
          if z.weight == 0 || !active z.i then none
          else
            match search t active ref capture plan js (child u z.i z.h) (budget-1) depth with
            | none => none
            | some left =>
              search t active ref capture plan js (child u z.i (reversePlane z.h)) left depth

def classify (t : Table) (active : Active) (ref : Marks) (capture : Bool)
    (plan : Schedule) : Option Nat :=
  search t active ref capture plan (ids active) (initialBoard t active) plan.limit 80

def border (m : Z2) : Rule :=
  [(1,0),(-1,0),(0,1),(0,-1)].map fun d => ⟨d, ip d m - 1750004⟩

def restricted (t : Table) (active : Active) (ref : Marks) : Board :=
  Array.ofFn fun i : Label => owner (if active i then
    (border (ref i)).foldl (fun zs h => intersectTile zs h 0) (startTile t active i)
    else [])

def refineCheck (t : Table) (active up : Active) (ref : Marks) : Bool :=
  match propagate t active (ids active) (restricted t active ref) 100 with
  | none => true
  | some u => confined u active ref 7996 && angles t.g u active up

end Sq28.Discrete
