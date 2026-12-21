import Sq28.Global.Configuration

/-! Sanity checks for the independent mask reduction. -/
namespace Sq28.Global
#print axioms all_quad
#print axioms to_canonical
#print axioms normalize

example : indexOK 0 1 2 3 0 = true := by decide +kernel
-- An unrelated entry, an out-of-range block or the wrong image fails.
example : indexOK 0 1 2 3 4 = false := by decide +kernel
example : indexOK 0 1 2 3 65535 = false := by decide +kernel
example : indexOK 0 1 2 3 1 = false := by decide +kernel
example : testPair 0 1 0 = false := by decide +kernel

end Sq28.Global
