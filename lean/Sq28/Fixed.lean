import Sq28.Integer

/-! Exact machine arithmetic used by the computational core. A center
coordinate uses 24 magnitude bits and a normal uses 28. The triple-product
comparison decomposes each operand in base 2^30. -/
namespace Sq28.Discrete

structure P where
  x : Int64
  y : Int64
  deriving Repr, DecidableEq

structure Wall where
  d : P
  t : Int64
  deriving Repr, DecidableEq

abbrev Fans := List Wall

def P.z (p : P) : Z2 := (p.x.toInt,p.y.toInt)
def narrow (p : Z2) : P := ⟨p.1.toInt64,p.2.toInt64⟩
def Wall.plane (h : Wall) : Plane := ⟨h.d.z,h.t.toInt⟩
def packPlane (h : Plane) : Wall := ⟨narrow h.d,h.t.toInt64⟩

@[inline] def within (x b : Int64) : Bool := decide (-b ≤ x ∧ x ≤ b)
@[inline] def small (p : P) : Bool := within p.x 16777216 && within p.y 16777216
@[inline] def normal (p : P) : Bool := within p.x 268435456 && within p.y 268435456
@[inline] def good (h : Wall) : Bool := normal h.d && within h.t 36028797018963968

def boxOK (b : Box) : Bool :=
  small (narrow b.lo) && small (narrow b.hi) &&
    (narrow b.lo).z == b.lo && (narrow b.hi).z == b.hi

def planeOK (h : Plane) : Bool :=
  good (packPlane h) && (packPlane h).plane == h

@[inline] def prod (d p : P) : Int64 := d.x*p.x + d.y*p.y
@[inline] def cr (d p : P) : Int64 := d.x*p.y - d.y*p.x
@[inline] def orient (a b c : P) : Int64 :=
  (a.x-c.x)*(b.y-c.y) - (a.y-c.y)*(b.x-c.x)

@[inline] def hi30 (x : Int64) : Int64 := x >>> 30
@[inline] def lo30 (x : Int64) : Int64 := x - hi30 x * 1073741824

/-- Test a*x ≥ b*y + c*z. At most 58 magnitude bits per input. -/
@[inline] def dominant (a x b y c z : Int64) : Bool :=
  let hh := hi30 a*hi30 x - hi30 b*hi30 y - hi30 c*hi30 z
  let mid := hi30 a*lo30 x + lo30 a*hi30 x -
    (hi30 b*lo30 y + lo30 b*hi30 y) - (hi30 c*lo30 z + lo30 c*hi30 z)
  let low := lo30 a*lo30 x - lo30 b*lo30 y - lo30 c*lo30 z
  decide (0 ≤ hh + hi30 (mid + hi30 low))

/-- Signed quotient rounded down for a positive denominator. -/
@[inline] def down (n d : Int64) : Int64 :=
  (if n < 0 then n - (d-1) else n) / d

/-- Compute floor(w*delta/d). The high quotient keeps the remaining
difference small, so its low 64 bits represent it exactly. -/
@[inline] def interpolate (w delta d : Int64) : Int64 :=
  let q := ((w >>> 21) * delta) / (d >>> 21)
  q + down (w*delta - q*d) d

end Sq28.Discrete
