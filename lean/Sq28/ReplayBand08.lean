import Sq28.Routes

namespace Sq28.Discrete

theorem passedBand08 : runRoute .coarse band08.toArray.flatten = true := by decide +native

end Sq28.Discrete

#print axioms Sq28.Discrete.passedBand08
