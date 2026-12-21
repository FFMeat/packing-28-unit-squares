import Sq28.Global.Assignment

open Sq28 Sq28.Global

#print axioms Sq28.Global.tangent_cover
#print axioms Sq28.Global.cover_first
#print axioms Sq28.Global.cover
#print axioms Sq28.Global.label_all

-- Removing the corner mark loses coverage in the first angular cell.
set_option maxHeartbeats 8000000 in
example :
    (frame (trigC 2) (trigD 2) (trigE 2) 2).check
      (marks.tail.map (transform (trigC 2) (trigD 2))) = false := by decide +kernel
-- A missing final interval must fail even when the preceding one succeeds.
example : runRange 4 [2] 0 = false := by decide +kernel
