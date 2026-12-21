import Sq28.Plane
import Sq28.Integer

/-! Real meaning of the integer placement certificate. All center, marker
and rounded reference coordinates here are scaled by 4,000,000. The integers
in a plane are unscaled normal coordinates and a scaled threshold. -/
namespace Sq28.Discrete

noncomputable def vec (p : Z2) : V := (p.1,p.2)

def rot (k : ℕ) (p : Z2) : Z2 :=
  match k % 4 with
  | 0 => p
  | 1 => turn p
  | 2 => -p
  | _ => -turn p

def Ray.rotate (v : Ray) (k : ℕ) : Ray := ⟨rot k v.d,v.len⟩

/-- Unique representative for each signed ray. The wrap endpoint is
represented using the first ray of the next quadrant. -/
def Grid.ray (g : Grid) (j : ℕ) : Ray :=
  (g.base (j % g.K)).rotate (j / g.K)

def axialWidth (v w : Ray) : ℤ :=
  2000000 * (|ip v.d w.d| + |det v.d w.d|) / v.len

def Grid.width (g : Grid) (a j : ℕ) : ℤ :=
  let n := g.ray j
  if g.incident a j then
    let dt := g.edge (a+1) - g.edge a
    2000000 * n.len * (2*g.q*g.q - dt*dt) / (2*g.q*g.q)
  else
    min (axialWidth (g.base a) n) (axialWidth (g.base (a+1)) n)

def Box.Has (b : Box) (z : V) : Prop :=
  b.lo.1 ≤ z.1 ∧ z.1 ≤ b.hi.1 ∧ b.lo.2 ≤ z.2 ∧ z.2 ≤ b.hi.2

def Plane.Holds (p : Plane) (z : V) : Prop := (p.t:ℝ) ≤ dot (vec p.d) z
def Hits (r : Rule) (z : V) : Prop := ∃ p ∈ r, p.Holds z

def Grid.ends (g : Grid) (a k : ℕ) : List Ray :=
  [g.ray (a+k*g.K),g.ray ((a+1+k*g.K) % (4*g.K))]

def Grid.own (g : Grid) (m : Z2) (a k : ℕ) : Rule :=
  (g.ends a k).map fun n => ⟨n.d, ip n.d m - 1998000*n.len⟩

def Grid.ban (g : Grid) (p : Z2) (a : ℕ) : Rule :=
  (List.range 4).flatMap fun k =>
    [a+k*g.K,(a+1+k*g.K) % (4*g.K)].map fun j =>
      let d := (g.ray j).d
      ⟨d, ip d p + g.width a j⟩

def Grid.useNearest (g : Grid) (m p : Z2) (a k : ℕ) : Bool :=
  (g.ends a k).all fun n => decide (0 < ip n.d (m-p))

def Grid.nearest (g : Grid) (m p : Z2) (a k : ℕ) : Rule :=
  (g.ends a k).flatMap fun n =>
    [1,2,3].map fun b =>
      let w := rot b n.d
      ⟨n.d-w, ip n.d m - ip w p⟩

structure Pose where
  bin : ℕ
  z : V

def Static (g : Grid) (marks : Marks) (active : Active) (i : Label) (p : Pose) : Prop :=
  p.bin < g.K ∧ (g.initial (marks i) p.bin).Has p.z ∧
  (∀ k : ℕ, k < 4 → Hits (g.own (marks i) p.bin k) p.z) ∧
  ∀ j : Label, i ≠ j →
    (active j = true → Hits (g.ban (marks j) p.bin) p.z) ∧
    (active j = false → ∀ k : ℕ, k < 4 →
      g.useNearest (marks i) (marks j) p.bin k = true →
      Hits (g.nearest (marks i) (marks j) p.bin k) p.z)

def Pair (g : Grid) (x y : Pose) : Prop :=
  ∃ j : ℕ, j < 4*g.K ∧
    (g.incident x.bin j = true ∨ g.incident y.bin j = true) ∧
    ((g.width x.bin j + g.width y.bin j : ℤ):ℝ) ≤ dot (vec (g.ray j).d) (x.z-y.z)

def Realized (g : Grid) (marks : Marks) (active : Active) (p : Label → Pose) : Prop :=
  (∀ i, active i = true → Static g marks active i (p i)) ∧
  (∀ i j, active i = true → active j = true → i ≠ j → Pair g (p i) (p j))

def InBoxes (reference : Marks) (active : Active) (p : Label → Pose) (r : ℤ) : Prop :=
  ∀ i, active i = true → (around (reference i) r).Has (p i).z

/-- Root implication. Only the canonical reference labels allow capture. -/
def Classified (g : Grid) (marks reference : Marks) (active : Active)
    (capture : Bool) : Prop :=
  ∀ p, Realized g marks active p → capture = true ∧ InBoxes reference active p 1749996

/-- The second pass starts with all orientations again. -/
def Refined (g : Grid) (marks reference : Marks) (active upright : Active) : Prop :=
  ∀ p, Realized g marks active p → InBoxes reference active p 1750004 →
    InBoxes reference active p 7996 ∧
    ∀ i, active i = true → g.angleOK (upright i) (p i).bin = true

end Sq28.Discrete
