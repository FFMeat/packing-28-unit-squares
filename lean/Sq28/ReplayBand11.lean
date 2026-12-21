import Sq28.Routes

namespace Sq28.Discrete

theorem passedBand11 : runRoute .coarse band11.toArray.flatten = true := by decide +native

end Sq28.Discrete

#print axioms Sq28.Discrete.passedBand11
