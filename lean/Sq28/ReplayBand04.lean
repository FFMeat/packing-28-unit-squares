import Sq28.Routes

namespace Sq28.Discrete

theorem passedBand04 : runRoute .coarse band04.toArray.flatten = true := by decide +native

end Sq28.Discrete

#print axioms Sq28.Discrete.passedBand04
