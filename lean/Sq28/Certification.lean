import Sq28.Rigidity
import Sq28.Global.Reduction
import Sq28.Checklist

/-! End-to-end implication from the exact finite tests. -/
namespace Sq28

theorem reduce_to_checks (h : Discrete.Checks) : GlobalReduction :=
  Global.global_of_results h.results h.refinement

theorem least_of_checks (h : Discrete.Checks) :
    IsLeast {L : ℝ | Feasible L} (side t) :=
  least_of_global (reduce_to_checks h)

theorem s28_of_checks (h : Discrete.Checks) : s28 = side t :=
  s28_of_global (reduce_to_checks h)

end Sq28
