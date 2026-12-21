import Sq28.Routes

namespace Sq28.Discrete

theorem passedBand10 : runRoute .coarse band10.toArray.flatten = true := by decide +native

end Sq28.Discrete

#print axioms Sq28.Discrete.passedBand10
