module
public import Tables121
public import Uniform121

@[expose] public section

/-! Insert the stronger bounds into the same public target. -/
noncomputable section
namespace Kernel28.Shared121
open Sq28 Sq28.Global Profile106
open Sq28.Discrete (enabled)
open Shared106 (active)
open Universal121 (amount)
open Slots120 (Distant)
open Strings121 (bill)
open Margin119 (largeOffsets)
set_option maxHeartbeats 4800000
set_option maxRecDepth 32768

def remaining : Array ℕ := Shared120.remaining

theorem count : remaining.size = 1288 := Shared120.count

def total (m : ℕ) (F : Label → Tile) :=
  (∑ i ∈ positions m, Margin119.shift F i)/4000000

structure Limits (m : ℕ) (F : Label → Tile) : Prop where
  previous : Shared120.Limits m F
  universal : ∀ other : ↥(positions m) → Label, 188995/100000 ≤ amount (active m F) other
  distant : 3 ≤ (Finset.univ.filter fun i : ↥(positions m) => Distant (F i)).card
  amountBound : ((bill m).1:ℝ)/4000000 ≤ total m F
  marks : (bill m).2 ≤ (largeOffsets m F).card

theorem limits {m : ℕ} {L : ℝ} {F : Label → Tile} (h : m ∈ remaining)
    (le : L ≤ board) (pl : Global.Placed L (enabled m) F) : Limits m F := by
  have pop : 28 ≤ Fintype.card ↥(positions m) := by
    rw [Fintype.card_coe,population m (Shared113.before h)]
  have q := Universal121.global (Shared107.assignment pl).1 le pop
  have r := Strings121.bounds le pl
  exact ⟨Shared120.limits h le pl,q.1,q.2,r.1,r.2⟩

theorem sample {m : ℕ} {L : ℝ} {F : Label → Tile} (h : m ∈ examples)
    (le : L ≤ board) (pl : Global.Placed L (enabled m) F) :
    (if m = 4291813343 then 266865/100000 else if m = 4294668255 ∨ m = 4294344671
      then 227930/100000 else if m = 4293328831 then 223630/100000 else 232230/100000) ≤ total m F := by
  have a := (Strings121.bounds le pl).1
  rw [Check121.samples m h] at a
  unfold total
  split_ifs at * <;> norm_num at a ⊢ <;> exact a

theorem two {m : ℕ} {L : ℝ} {F : Label → Tile} (h : m ∈ Check121.two)
    (le : L ≤ board) (pl : Global.Placed L (enabled m) F) :
    2 ≤ total m F := by
  have q : 8000000 ≤ (bill m).1 := of_decide_eq_true (Array.mem_filter.mp h).2
  have c : (8000000:ℝ) ≤ (bill m).1 := by exact_mod_cast q
  unfold total
  linarith only [(Strings121.bounds le pl).1,c]

theorem more {m : ℕ} {L : ℝ} {F : Label → Tile} (h : m ∈ Check121.more)
    (le : L ≤ board) (pl : Global.Placed L (enabled m) F) :
    5/2 ≤ total m F := by
  have q : 10000000 ≤ (bill m).1 := of_decide_eq_true (Array.mem_filter.mp h).2
  have c : (10000000:ℝ) ≤ (bill m).1 := by exact_mod_cast q
  unfold total
  linarith only [(Strings121.bounds le pl).1,c]

theorem needed {L : ℝ} (f : Feasible L) (lt : L < side t) :
    ∃ m ∈ remaining, ∃ F, Global.Placed L (enabled m) F ∧ Limits m F := by
  obtain ⟨m,hm,F,pl⟩ := Shared109.needed f lt
  exact ⟨m,hm,F,pl,limits hm (lt.le.trans Global.square_board) pl⟩

def Restricted (m : ℕ) : Prop :=
  ∀ L : ℝ, L < side t → ∀ F, Global.Placed L (enabled m) F → Limits m F → False

theorem close (check : ∀ m ∈ remaining, Restricted m) :
    ∀ m ∈ Shared109.remaining, NotSmaller m :=
  fun m hm L lt F pl => check m hm L lt F pl (limits hm (lt.le.trans Global.square_board) pl)

theorem complete (check : ∀ m ∈ remaining, Restricted m) :
    ∃ r : ℝ, 27/100 < r ∧ r < 28/100 ∧
      r^6 + 8*r^5 - 13*r^4 - 4*r^3 + 3*r^2 - 4*r + 1 = 0 ∧
      (∀ x : ℝ, 27/100 < x → x < 28/100 →
        x^6 + 8*x^5 - 13*x^4 - 4*x^3 + 3*x^2 - 4*x + 1 = 0 → x = r) ∧
      ∀ L : ℝ,
        (∃ (o : Fin 28 → ℝ × ℝ) (θ : Fin 28 → ℝ),
          let Q : Fin 28 → Set (ℝ × ℝ) := fun i =>
            (fun x : ℝ × ℝ =>
              ((o i).1 + x.1 * Real.cos (θ i) - x.2 * Real.sin (θ i),
               (o i).2 + x.1 * Real.sin (θ i) + x.2 * Real.cos (θ i))) ''
            (Set.Icc 0 1 ×ˢ Set.Icc 0 1)
          (∀ i, Q i ⊆ Set.Icc 0 L ×ˢ Set.Icc 0 L) ∧
          ∀ i j, i ≠ j → Disjoint (interior (Q i)) (interior (Q j))) ↔
        (7 + 6*r - r^2) / (1 + 2*r - r^2) ≤ L :=
  Shared109.complete (close check)

#print axioms count
#print axioms limits
#print axioms two
#print axioms more
#print axioms sample
#print axioms needed
#print axioms close
#print axioms complete
end Kernel28.Shared121
