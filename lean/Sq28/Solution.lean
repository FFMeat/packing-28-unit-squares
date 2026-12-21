import Sq28.Exact
import Sq28.Count
import Sq28.Results

/-! Unconditional minimum, in both coordinate systems. -/
namespace Sq28

theorem global_reduction : GlobalReduction :=
  Global.global_of_results Discrete.all_results Discrete.bridge_result

theorem least_side : IsLeast {L : ℝ | Feasible L} (side t) :=
  least_of_global global_reduction

theorem s28_eq : s28 = side t := s28_of_global global_reduction

theorem s28_bounds :
    58244446166740592969586 / 10^22 < s28 ∧ s28 < 58244446166740592969587 / 10^22 :=
  s28_eq.symm ▸ side_bounds

theorem uniqueness {f : Fin 28 → Tile} (hf : Packing (side t) f) : Global.SamePacking f :=
  Global.unique_at_optimum Discrete.all_results Discrete.bridge_result local_rigidity hf

theorem stability {L : ℝ} (hB : L ≤ 582445/100000)
    {f : Fin 28 → Tile} (hf : Packing L f) :
    ∃ g, Global.Corresponds f g ∧ Packing L g ∧ Stable L g :=
  stability_of_checks Discrete.verified hB hf

namespace Original

theorem optimum : IsLeast {L : ℝ | Admissible L} (side t) := least_of_centered least_side

theorem criterion (L : ℝ) : Admissible L ↔ side t ≤ L := criterion_of_least optimum L

theorem minimum : sInf {L : ℝ | Admissible L} = side t := optimum.csInf_eq

private theorem model_tilt (L : ℝ) (o : V) (θ : ℝ) :
    inclination (model L o θ).u = tilt θ := rfl

theorem optimal_tilts {o : Fin 28 → V} {θ : Fin 28 → ℝ}
    (wall : ∀ i, square (o i) (θ i) ⊆ board (side t))
    (pair : ∀ i j, i ≠ j → Disjoint (interior (square (o i) (θ i)))
      (interior (square (o j) (θ j)))) :
    ∃ S : Finset (Fin 28), S.card = 12 ∧ Sᶜ.card = 16 ∧
      ∀ i, tilt (θ i) = if i ∈ S then designAngle else 0 := by
  have fit := (packing_iff (side t) o θ).mp ⟨wall,pair⟩
  obtain ⟨S,n,m,H⟩ := exact_tilts (uniqueness fit)
  refine ⟨S,n,m,fun i => ?_⟩
  exact (model_tilt (side t) (o i) (θ i)).symm.trans (H i)

theorem count_tilts {L : ℝ} (hB : L ≤ 582445/100000)
    {o : Fin 28 → V} {θ : Fin 28 → ℝ}
    (wall : ∀ i, square (o i) (θ i) ⊆ board L)
    (pair : ∀ i j, i ≠ j → Disjoint (interior (square (o i) (θ i)))
      (interior (square (o j) (θ j)))) :
    ∃ S : Finset (Fin 28), S.card = 12 ∧ Sᶜ.card = 16 ∧
      (∀ i ∈ S, 30288/1000 < degrees (tilt (θ i)) ∧ degrees (tilt (θ i)) < 30295/1000) ∧
      ∀ i ∉ S, degrees (tilt (θ i)) < 32/10000 := by
  have fit := (packing_iff L o θ).mp ⟨wall,pair⟩
  obtain ⟨S,n,m,big,small⟩ := ranges_of_checks Discrete.verified hB fit
  refine ⟨S,n,m,?_,?_⟩
  · intro i hi
    rw [← model_tilt L (o i)]
    exact big i hi
  · intro i hi
    rw [← model_tilt L (o i)]
    exact small i hi

end Original

theorem squares_in_squares_28 :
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
  Original.statement_of_least Original.optimum

end Sq28
