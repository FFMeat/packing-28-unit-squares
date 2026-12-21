import Sq28.Certification
import Sq28.Original

/-! Transfer to the literal closed board with a separate corner and rotation
parameter for each unit square. -/
namespace Sq28.Original

theorem least_of_centered (h : IsLeast {L : ℝ | Feasible L} (side t)) :
    IsLeast {L : ℝ | Admissible L} (side t) := by
  refine ⟨(admissible_iff _).mpr h.1,?_⟩
  exact fun L hL => h.2 ((admissible_iff L).mp hL)

theorem larger {L : ℝ} (hL : side t ≤ L) : Admissible L :=
  (admissible_iff _).mpr ⟨reference,packing_mono packing_reference hL⟩

theorem criterion_of_least (h : IsLeast {L : ℝ | Admissible L} (side t)) (L : ℝ) :
    Admissible L ↔ side t ≤ L := ⟨fun hL => h.2 hL,larger⟩

theorem statement_of_least (h : IsLeast {L : ℝ | Admissible L} (side t)) :
    ∃ r : ℝ, 27/100 < r ∧ r < 28/100 ∧ poly r = 0 ∧
      (∀ x : ℝ, 27/100 < x → x < 28/100 → poly x = 0 → x = r) ∧
      ∀ L : ℝ, Admissible L ↔ (7 + 6*r - r^2) / (1 + 2*r - r^2) ≤ L :=
  ⟨t,t_coarse.1,t_coarse.2,poly_t,fun _ => root_unique,criterion_of_least h⟩

end Sq28.Original
