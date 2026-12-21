import Sq28.Search
import Sq28.DiscreteData

/-! Exact finite predicates. A batch shares projections, static rules
and initial boxes but infers nothing from the order of the input. -/
namespace Sq28.Discrete

def source (g : Grid) : Source :=
  ⟨g, marks, g.ray, g.width, g.own, g.ban, g.useNearest, g.nearest⟩

def isRef (m : ℕ) : Bool :=
  (List.finRange 32).all fun i => enabled m i == refMask i

def testOne (t : Table) (plan : Schedule) (m : ℕ) : Bool :=
  (classify t (enabled m) refPos (isRef m) plan).isSome

def batch (g : Grid) (plan : Schedule) (ms : Array ℕ) : Bool :=
  let c := source g
  inputOK c &&
    let t := table c
    ms.all (testOne t plan)

def bridgeTest : Bool :=
  let c := source bridge
  inputOK c && refineCheck (table c) refMask upright refPos

end Sq28.Discrete
