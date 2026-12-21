import Sq28.Routes

namespace Sq28.Discrete

theorem passedFine : runRoute .fine canonicalMasks = true := by decide +native

end Sq28.Discrete

#print axioms Sq28.Discrete.passedFine
