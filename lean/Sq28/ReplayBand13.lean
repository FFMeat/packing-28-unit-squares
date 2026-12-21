import Sq28.Routes

namespace Sq28.Discrete

theorem passedBand13 : runRoute .coarse band13.toArray.flatten = true := by decide +native

end Sq28.Discrete

#print axioms Sq28.Discrete.passedBand13
