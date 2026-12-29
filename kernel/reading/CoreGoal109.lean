module
public import Rows109At0
public import Rows109At12
public import Rows109At24
public import Rows109At36
public import Rows109At48
public import Rows109At60

@[expose] public section

namespace Kernel28.Ledger109
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

def data : List (Array Nat) := [
  row0,row1,row2,row3,row4,row5,row6,row7,row8,
  row9,row10,row11,row12,row13,row14,row15,row16,row17,
  row18,row19,row20,row21,row22,row23,row24,row25,row26,
  row27,row28,row29,row30,row31,row32,row33,row34,row35,
  row36,row37,row38,row39,row40,row41,row42,row43,row44,
  row45,row46,row47,row48,row49,row50,row51,row52,row53,
  row54,row55,row56,row57,row58,row59,row60,row61,row62,
  row63,row64,row65,row66,row67,row68,row69,row70,row71]
def snapshot : Array Nat := data.toArray.flatten

theorem rows : Ledger108.data.map select = data :=
  stack0 (stack12 (stack24 (stack36 (stack48 (stack60 (xs:=[]) (ys:=[]) rfl)))))

theorem exact_table : Shared108.remaining.filter (fun m => !Screen.hit Spread109.images m) =
    snapshot := by
  unfold Shared108.remaining Ledger108.snapshot
  rw [Shared88.spread]
  exact congrArg (fun ds : List (Array Nat) => ds.toArray.flatten) rows

#print axioms rows
#print axioms exact_table
end Kernel28.Ledger109

namespace Kernel28.Shared109
open Sq28 Sq28.Discrete
set_option maxRecDepth 32768
set_option maxHeartbeats 9000000

def remaining : Array ℕ := Ledger109.snapshot

theorem subset {m : ℕ} : m ∈ remaining ↔
    m ∈ Shared108.remaining ∧ Screen.hit Spread109.images m = false := by
  rw [remaining, ← Ledger109.exact_table]
  simp only [Array.mem_filter, Bool.not_eq_true']

theorem count : remaining.size = 1288 := by
  unfold remaining Ledger109.snapshot
  rw [Array.size_flatten,← Array.sum_toList,Array.toList_map,List.toList_toArray]
  decide +kernel

theorem needed {L : ℝ} (f : Feasible L) (lt : L < side t) :
    ∃ m ∈ remaining, ∃ F, Global.Placed L (enabled m) F := by
  obtain ⟨m,hm,F,p⟩ := Shared108.needed f lt
  exact ⟨m,subset.mpr ⟨hm,Spread109.blocked.miss (lt.le.trans Global.square_board) p⟩,F,p⟩

theorem criterion (check : ∀ m ∈ remaining, NotSmaller m) :
    IsLeast {L : ℝ | Original.Admissible L} (side t) := by
  apply Shared108.criterion
  intro m hm L lt F p
  exact check m (subset.mpr ⟨hm,Spread109.blocked.miss (lt.le.trans Global.square_board) p⟩) L lt F p

theorem complete (check : ∀ m ∈ remaining, NotSmaller m) :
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
  Original.statement_of_least (criterion check)

#print axioms subset
#print axioms count
#print axioms needed
#print axioms criterion
#print axioms complete
end Kernel28.Shared109
