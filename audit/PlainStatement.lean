import Sq28.Solution

/-! A downstream user can recover the geometric minimum without naming any
project definitions other than the one public theorem. -/
noncomputable section
namespace Independent28

def polynomial (x : ℝ) : ℝ :=
  x^6 + 8*x^5 - 13*x^4 - 4*x^3 + 3*x^2 - 4*x + 1

def length (r : ℝ) : ℝ := (7 + 6*r - r^2) / (1 + 2*r - r^2)

def tile (o : ℝ × ℝ) (θ : ℝ) : Set (ℝ × ℝ) :=
  (fun x : ℝ × ℝ =>
    (o.1 + x.1 * Real.cos θ - x.2 * Real.sin θ,
     o.2 + x.1 * Real.sin θ + x.2 * Real.cos θ)) ''
  (Set.Icc 0 1 ×ˢ Set.Icc 0 1)

def sides : Set ℝ :=
  {L | ∃ (o : Fin 28 → ℝ × ℝ) (θ : Fin 28 → ℝ),
    (∀ i, tile (o i) (θ i) ⊆ Set.Icc 0 L ×ˢ Set.Icc 0 L) ∧
    ∀ i j, i ≠ j → Disjoint (interior (tile (o i) (θ i))) (interior (tile (o j) (θ j)))}

theorem endpoint :
    ∃ r : ℝ, 27/100 < r ∧ r < 28/100 ∧ polynomial r = 0 ∧
      (∀ x : ℝ, 27/100 < x → x < 28/100 → polynomial x = 0 → x = r) ∧
      IsLeast sides (length r) ∧ sInf sides = length r := by
  obtain ⟨r,lo,hi,zero,unique,criterion⟩ := Sq28.squares_in_squares_28
  have fits (L : ℝ) : L ∈ sides ↔ length r ≤ L := criterion L
  have least : IsLeast sides (length r) :=
    ⟨(fits _).mpr le_rfl,fun L h => (fits L).mp h⟩
  exact ⟨r,lo,hi,zero,unique,least,least.csInf_eq⟩

end Independent28
#print axioms Independent28.endpoint
