module
public import CoreGoal159

namespace Kernel28.Consumer
public theorem fromPublicStatement :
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
  Sq28.squares_in_squares_28

#print axioms Sq28.squares_in_squares_28
#print axioms fromPublicStatement
end Kernel28.Consumer
