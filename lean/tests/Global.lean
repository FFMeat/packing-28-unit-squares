import Sq28.Global.Reduction
open Sq28 Sq28.Discrete
#print axioms Sq28.Global.Good.pair
#print axioms Sq28.Global.Placed.realize
#print axioms Sq28.Global.real_to_discrete
#print axioms Sq28.Global.take_active
#print axioms Sq28.Global.recover_all
#print axioms Sq28.Global.global_of_results

example (cases : ∀ m ∈ canonicalMasks, Result m)
    (bridgeOK : BridgeResult) : GlobalReduction :=
  Sq28.Global.global_of_results cases bridgeOK

open Sq28.Global
-- A gap at either end, a nonpositive scale or a repeated cut is invalid.
example : checkGrid ⟨8,#[1,2,8]⟩ = false := by decide +kernel
example : checkGrid ⟨8,#[0,4,7]⟩ = false := by decide +kernel
example : checkGrid ⟨0,#[0]⟩ = false := by decide +kernel
example : checkGrid ⟨8,#[0,3,3,8]⟩ = false := by decide +kernel
example : checkGrid ⟨8,#[0,3,8]⟩ = true := by decide +kernel
-- A change of 10 scaled units breaks the first center witness.
example : closeCenter (Design.ref 0).x ((refPos (idx 0)).1+10) = false := by decide +kernel
