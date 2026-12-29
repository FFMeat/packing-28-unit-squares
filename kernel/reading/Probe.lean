module
public import Ledger

@[expose] public section

/-! The rays are the columns of a calculation for a single witness point.
The point coordinates act as scalars, so an eight-hundred-ray inequality is
checked in one pass over large integer literals. -/
namespace Kernel28.Probe
open Columns Ledger

structure Rays where
  px : Nat
  nx : Nat
  py : Nat
  ny : Nat

structure Angle where
  width : Nat
  owner : Nat

def prepare (n : Nat) (r : Rays) :=
  capped n r.px 28 && capped n r.nx 28 && capped n r.py 28 && capped n r.ny 28

def x (p : Nat) := (p >>> 25) % 33554432
def y (p : Nat) := p % 33554432
def opp (a : Nat) := 33554432-a

def compute (r : Rays) (p : Nat) :=
  pair r.px r.nx (x p) (opp (x p)) + pair r.py r.ny (y p) (opp (y p))

def value (r : Rays) (p j : Nat) :=
  atRow j r.px * x p + atRow j r.nx * opp (x p) +
    (atRow j r.py * y p + atRow j r.ny * opp (y p))

def combine (n : Nat) (u : Angle) (c : Caps) :=
  Columns.choose n u.owner c.owned c.all

def alternate (n : Nat) (u : Angle) (c : Caps) :=
  Columns.choose n u.owner c.all c.owned

def origin (n : Nat) (u : Angle) (z : Nat) (c : Caps) :=
  Columns.none n (gt n (combine n u c) (z + u.width))

def contact (n : Nat) (u : Angle) (z : Nat) (c : Caps) :=
  every n (gt n (alternate n u c + u.width) z)

variable {n z j : Nat} {r : Rays} {u : Angle} {c : Caps}

theorem oneTerm {a b k : Nat} (ha : capped n a 28 = true) (hb : capped n b 28 = true)
    (hk : k ≤ 33554432) : Bounded n (pair a b k (opp k)) (2^54) ∧
    ∀ j<n, atRow j (pair a b k (opp k)) = atRow j a * k + atRow j b * opp k := by
  have ax := cap_sound (n:=n) (z:=a) (by decide : 28 ≤ 64) ha
  have bx := cap_sound (n:=n) (z:=b) (by decide : 28 ≤ 64) hb
  have h : opp k ≤ 33554432 := Nat.sub_le _ _
  have p : (2^28-1)*k ≤ 2^53 := by omega
  have q : (2^28-1)*opp k ≤ 2^53 := by omega
  have big : 2^54 < base := by decide
  obtain ⟨a₀,a₁⟩ := mul_safe (a:=k) ax (by omega)
  obtain ⟨b₀,b₁⟩ := mul_safe (a:=opp k) bx (by omega)
  obtain ⟨c₀,c₁⟩ := sum_safe a₀ b₀ (by omega)
  refine ⟨fun i hi => Nat.le_trans (c₀ i hi) (by omega),?_⟩
  intro i hi
  rw [pair,c₁ i hi,a₁ i hi,b₁ i hi]

theorem compute_ok (pr : prepare n r = true) (p : Nat) :
    Bounded n (compute r p) (2^55) ∧
    ∀ j<n, atRow j (compute r p) = value r p j := by
  simp only [prepare,Bool.and_eq_true] at pr
  have hx : x p ≤ 33554432 := Nat.le_of_lt (Nat.mod_lt _ (by decide))
  have hy : y p ≤ 33554432 := Nat.le_of_lt (Nat.mod_lt _ (by decide))
  obtain ⟨b₀,b₁⟩ := oneTerm pr.1.1.1 pr.1.1.2 hx
  obtain ⟨c₀,c₁⟩ := oneTerm pr.1.2 pr.2 hy
  obtain ⟨d₀,d₁⟩ := sum_safe b₀ c₀ (by decide)
  refine ⟨d₀,?_⟩
  intro i hi
  rw [compute,d₁ i hi,b₁ i hi,c₁ i hi,value]

theorem limits (a : Admissible n c) (u : Angle) :
    Bounded n (combine n u c) (2^56-1) ∧ Bounded n (alternate n u c) (2^56-1) := by
  constructor
  · intro i hi
    rw [combine,row_choose hi]
    split
    · exact a.b i hi
    · exact a.a i hi
  · intro i hi
    rw [alternate,row_choose hi]
    split
    · exact a.a i hi
    · exact a.b i hi

theorem origin_ok (a : Admissible n c) (w : Bounded n u.width (2^49))
    (b : Bounded n z (2^55)) (o : origin n u z c = true) (hj : j<n) :
    atRow j c.all ≤ atRow j z + atRow j u.width ∧
    (on j u.owner → atRow j c.owned ≤ atRow j z + atRow j u.width) := by
  have e := (limits a u).1
  obtain ⟨h,p⟩ := sum_safe b w (by decide)
  have t := none_sound (n:=n) (z:=gt n (combine n u c) (z+u.width)) o hj
  rw [gt_sound hj (Less.of_bound e (by decide)) (Less.of_bound h (by decide)),
    p j hj,combine,row_choose hj] at t
  have q := a.le j hj
  unfold on
  split at t <;> simp_all <;> omega

theorem contact_ok (a : Admissible n c) (w : Bounded n u.width (2^49))
    (b : Bounded n z (2^55)) (o : contact n u z c = true) (hj : j<n) :
    atRow j z < atRow j c.owned + atRow j u.width ∧
    (on j u.owner → atRow j z < atRow j c.all + atRow j u.width) := by
  have e := (limits a u).2
  obtain ⟨h,p⟩ := sum_safe e w (by decide)
  have t := every_sound (n:=n) (z:=gt n (alternate n u c+u.width) z) o hj
  rw [gt_sound hj (Less.of_bound h (by decide)) (Less.of_bound b (by decide)),
    p j hj,alternate,row_choose hj] at t
  have q := a.le j hj
  unfold on
  split at t <;> simp_all <;> omega

#print axioms compute_ok
#print axioms origin_ok
#print axioms contact_ok
end Kernel28.Probe
