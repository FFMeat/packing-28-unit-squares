import Sq28.Routes

namespace Sq28.Discrete

theorem passedMixed : runRoute .mixed canonicalMasks = true := by decide +native

end Sq28.Discrete

#print axioms Sq28.Discrete.passedMixed
