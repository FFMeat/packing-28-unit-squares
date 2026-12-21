import Sq28.Routes

namespace Sq28.Discrete

theorem passedBand03 : runRoute .coarse band03.toArray.flatten = true := by decide +native

end Sq28.Discrete

#print axioms Sq28.Discrete.passedBand03
