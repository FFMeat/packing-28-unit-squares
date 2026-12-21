import Sq28.Batch

/-! Ties and adversarial inputs at the word, clipping and search interfaces. -/
namespace Sq28.Discrete

-- Both products are far larger than a signed machine word.
example : dominant (2^57+3) (2^57+3) (2^57+2) (2^57+4) 1 1 = true := by decide +kernel
example : dominant (2^57+3) (2^57+3) (2^57+2) (2^57+4) 1 2 = false := by decide +kernel
example : dominant (-(2^57+3)) (2^57+3) (-(2^57+2)) (2^57+4) 1 (-1) = true := by
  decide +kernel
example : interpolate 36028797018963967 33554432 72057594037927935 = 16777215 := by
  decide +kernel
example : interpolate 36028797018963967 (-33554432) 72057594037927935 = -16777216 := by
  decide +kernel
example : interpolate 1 (-1) 2 = -1 := by decide +kernel
example : interpolate 1125899906842624 (-3) 1125899906842624 = -3 := by decide +kernel

-- Inputs that truncate to an innocuous looking value must be rejected.
example : widthOK (2^64) = false := by decide +kernel
example : planeOK ⟨(0,0),-(2^64)⟩ = false := by decide +kernel
example : boxOK ⟨(2^64+1,2),(3,4)⟩ = false := by decide +kernel
example : widthOK (2^50) = true := by decide +kernel
example : widthOK (2^50+1) = false := by decide +kernel

private def region := corners ⟨0,0⟩ ⟨10,10⟩
private def emptyAfter (r : Fans) := ((clip region r).getD region).isEmpty
-- A supporting edge and an isolated touching corner survive a closed cut.
example : emptyAfter [⟨⟨1,0⟩,10⟩] = false := by decide +kernel
example : emptyAfter [⟨⟨1,1⟩,20⟩] = false := by decide +kernel
example : emptyAfter [⟨⟨1,1⟩,21⟩] = true := by decide +kernel
example : emptyAfter [⟨⟨1,1⟩,21⟩,⟨⟨-1,-1⟩,0⟩] = false := by decide +kernel
example : emptyAfter [] = true := by decide +kernel
example : fence region [⟨5,11⟩] = false := by decide +kernel
example : fence region [⟨5,10⟩] = true := by decide +kernel

-- A closed split covers the equality point on both sides.
example : hits [packPlane ⟨(1,1),10⟩] ⟨3,7⟩ = true := by decide +kernel
example : hits [packPlane (reversePlane ⟨(1,1),10⟩)] ⟨3,7⟩ = true := by decide +kernel

-- Even an immediate contradiction cannot pass if no node can be checked.
private def tiny : Table := ⟨⟨1,#[0,1]⟩,[],#[],#[]⟩
example : search tiny (fun _ => true) marks false ⟨false,0,0⟩ [0] #[] 0 1 = none := by
  decide +kernel
example : search tiny (fun _ => true) marks false ⟨false,0,0⟩ [0] #[] 1 0 = none := by
  decide +kernel
example : search tiny (fun _ => true) marks false ⟨false,0,1⟩ [0] #[] 1 1 = some 0 := by
  decide +kernel

end Sq28.Discrete
