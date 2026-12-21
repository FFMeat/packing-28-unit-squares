/-! Exact computational primitives shared by the geometric specifications
and the executable polygon checker. -/
namespace Sq28.Discrete

abbrev Label := Fin 32
abbrev Z2 := Int × Int
abbrev Marks := Label → Z2
abbrev Active := Label → Bool

def ip (p q : Z2) : Int := p.1*q.1 + p.2*q.2
def det (p q : Z2) : Int := p.1*q.2 - p.2*q.1
def turn (p : Z2) : Z2 := (-p.2,p.1)

structure Ray where
  d : Z2
  len : Int
  deriving Repr, DecidableEq

structure Grid where
  q : Int
  cuts : Array Int
  deriving Repr

def Grid.K (g : Grid) : Nat := g.cuts.size - 1
def Grid.edge (g : Grid) (k : Nat) : Int := g.cuts[k]?.getD 0
def Grid.base (g : Grid) (k : Nat) : Ray :=
  let a := g.edge k
  ⟨(g.q*g.q-a*a,2*g.q*a),g.q*g.q+a*a⟩

def Grid.incident (g : Grid) (a j : Nat) : Bool :=
  j % g.K == a || j % g.K == (a+1) % g.K

def wall (v : Ray) : Int := 11648900 - 2000000 * (v.d.1 + v.d.2) / v.len

structure Box where
  lo : Z2
  hi : Z2
  deriving Repr, DecidableEq

def around (m : Z2) (r : Int) : Box := ⟨(m.1-r,m.2-r),(m.1+r,m.2+r)⟩

def Grid.initial (g : Grid) (m : Z2) (a : Nat) : Box :=
  let w := max (wall (g.base a)) (wall (g.base (a+1)))
  ⟨(max (-w) (m.1-2840000),max (-w) (m.2-2840000)),
    (min w (m.1+2840000),min w (m.2+2840000))⟩

structure Plane where
  d : Z2
  t : Int
  deriving Repr, DecidableEq

abbrev Rule := List Plane

def Grid.angleOK (g : Grid) (upright : Bool) (a : Nat) : Bool :=
  let l := g.edge a
  let r := g.edge (a+1)
  if upright then decide (500*r ≤ g.q ∨ 500*(g.q-l) ≤ g.q+l)
  else decide (g.q*(270677-2000) ≤ 1000000*l ∧ 1000000*r ≤ g.q*(270676+2000))

end Sq28.Discrete
