import Sq28.Coeff
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Sparse combinations. A bump changes exactly one tile's three
coefficients. Each checked row is charged its own nonnegative weight. -/
namespace Sq28
namespace Combination

abbrev Field := TileId → Coeff
abbrev Hint := RowId × ℕ

def empty : Field := fun _ => Coeff.zero
def bump (f : Field) (i : TileId) (u : Coeff) : Field :=
  fun k => if i = k then (f k).add u else f k

noncomputable def evalF (f : Field) (F : TileId → Tile) : ℝ :=
  ∑ i, (f i).value (reference i) (F i)

def radius (f : Field) : ℤ := ∑ i, (f i).radius

theorem eval_empty (F : TileId → Tile) : evalF empty F = 0 := by simp [evalF,empty]

theorem eval_bump (F : TileId → Tile) (f : Field) (i : TileId) (u : Coeff) :
    evalF (bump f i u) F = evalF f F + u.value (reference i) (F i) := by
  have h (k : TileId) :
      (bump f i u k).value (reference k) (F k) =
        (f k).value (reference k) (F k) + if i = k then u.value (reference k) (F k) else 0 := by
    by_cases hk : i = k <;> simp [bump,hk]
  simp only [evalF,h,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem eval_radius {F : TileId → Tile} {h : ℝ} (f : Field)
    (hc : ∀ i, Close h (reference i) (F i)) :
    2*10^16 * evalF f F ≤ (radius f : ℝ)*h := by
  unfold evalF radius
  rw [Finset.mul_sum,Int.cast_sum,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (f i).bound (hc i)

def term (v : Contact) (i : TileId) : Coeff := v.n.coef v.point (Design.ref i)

theorem eval_term (F : TileId → Tile) (v : Contact) (i : TileId) :
    (term v i).value (reference i) (F i) =
      linPt (reference i) (F i) v.point.tile.z v.n.vec :=
  Dir.coef_ok v.n (Design.ref_ok i) v.point_ok (F i)

def applyRow (f : Field) (v : Contact) (w : ℤ) : Field :=
  let l := bump f v.i (Coeff.mul (-w) (term v v.i))
  match v.j with
  | none => l
  | some j => bump l j (Coeff.mul w (term v j))

theorem eval_row (F : TileId → Tile) (f : Field) (v : Contact) (w : ℤ) :
    evalF (applyRow f v w) F = evalF f F + w * v.value F := by
  cases h : v.j <;> simp [applyRow,h,eval_bump,eval_term,Contact.value]; ring

def applyHints (f : Field) : List Hint → Field
  | [] => f
  | (r,w) :: ls => applyRow (applyHints f ls) (contactAt r) w

def expense : List Hint → ℤ
  | [] => 0
  | (r,w) :: ls => (w:ℤ) * (contactAt r).cost + expense ls

theorem cost_nonneg (v : Contact) : 0 ≤ v.cost := by
  unfold Contact.cost
  split <;> norm_num

theorem expense_nonneg (ls : List Hint) : 0 ≤ expense ls := by
  induction ls with
  | nil => exact le_refl _
  | cons p ls ih =>
    obtain ⟨r,w⟩ := p
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) (cost_nonneg _)) ih

def wallMass : List Hint → ℤ
  | [] => 0
  | (r,w) :: ls => (w:ℤ) * (contactAt r).wall + wallMass ls

theorem eval_lower_at {L : ℝ} {F : TileId → Tile} {h : ℝ} (f : Field) (ls : List Hint)
    (hf : Packing L F) (hc : ∀ i, Close h (reference i) (F i)) :
    evalF f F - (expense ls : ℝ) / 25 * h^2 - (wallMass ls : ℝ) * (L-side t)/2 ≤
      evalF (applyHints f ls) F := by
  induction ls with
  | nil => simp [applyHints,expense,wallMass]
  | cons p ls ih =>
    obtain ⟨r,w⟩ := p
    have hr := Contact.row_at (checked_contacts r) hf hc
    have hw := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg w)
    rw [applyHints,eval_row,expense,wallMass]
    push_cast
    linarith only [hw,ih]

theorem eval_lower {F : TileId → Tile} {h : ℝ} (f : Field) (ls : List Hint)
    (hf : Packing (side t) F) (hc : ∀ i, Close h (reference i) (F i)) :
    evalF f F - (expense ls : ℝ) / 25 * h^2 ≤ evalF (applyHints f ls) F := by
  simpa using eval_lower_at f ls hf hc

end Combination
end Sq28
