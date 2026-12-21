import Sq28.Checklist
import Sq28.ReplayBridge
import Sq28.ReplayBand00
import Sq28.ReplayBand01
import Sq28.ReplayBand02
import Sq28.ReplayBand03
import Sq28.ReplayBand04
import Sq28.ReplayBand05
import Sq28.ReplayBand06
import Sq28.ReplayBand07
import Sq28.ReplayBand08
import Sq28.ReplayBand09
import Sq28.ReplayBand10
import Sq28.ReplayBand11
import Sq28.ReplayBand12
import Sq28.ReplayBand13
import Sq28.ReplayBand14
import Sq28.ReplayBand15
import Sq28.ReplayBand16
import Sq28.ReplayBand17
import Sq28.ReplayBand18
import Sq28.ReplayBand19
import Sq28.ReplayBand20
import Sq28.ReplayFocus
import Sq28.ReplayMedium
import Sq28.ReplayFine
import Sq28.ReplayMixed
import Sq28.ReplayExtra

/-! Assemble the evaluated instances. The refinement and the
exclusion pass have disjoint sets of computational dependencies. -/
namespace Sq28.Discrete

theorem case_checks : CaseChecks where
  block00 := passedBand00
  block01 := passedBand01
  block02 := passedBand02
  block03 := passedBand03
  block04 := passedBand04
  block05 := passedBand05
  block06 := passedBand06
  block07 := passedBand07
  block08 := passedBand08
  block09 := passedBand09
  block10 := passedBand10
  block11 := passedBand11
  block12 := passedBand12
  block13 := passedBand13
  block14 := passedBand14
  block15 := passedBand15
  block16 := passedBand16
  block17 := passedBand17
  block18 := passedBand18
  block19 := passedBand19
  block20 := passedBand20
  focus := passedFocus
  medium := passedMedium
  fine := passedFine
  mixed := passedMixed
  extra := passedExtra

theorem verified : Checks := ⟨case_checks, passedBridge⟩

theorem all_results : ∀ m ∈ canonicalMasks, Result m := case_checks.results

theorem bridge_result : BridgeResult := bridge_sound passedBridge

end Sq28.Discrete
