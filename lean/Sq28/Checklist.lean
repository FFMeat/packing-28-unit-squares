import Sq28.BatchSound

/-! Finite statements, separated from every evaluation. This proof uses
only propositional elimination and the structural equality bands_all. -/
namespace Sq28.Discrete

structure CaseChecks : Prop where
  block00 : runRoute .coarse band00.toArray.flatten = true
  block01 : runRoute .coarse band01.toArray.flatten = true
  block02 : runRoute .coarse band02.toArray.flatten = true
  block03 : runRoute .coarse band03.toArray.flatten = true
  block04 : runRoute .coarse band04.toArray.flatten = true
  block05 : runRoute .coarse band05.toArray.flatten = true
  block06 : runRoute .coarse band06.toArray.flatten = true
  block07 : runRoute .coarse band07.toArray.flatten = true
  block08 : runRoute .coarse band08.toArray.flatten = true
  block09 : runRoute .coarse band09.toArray.flatten = true
  block10 : runRoute .coarse band10.toArray.flatten = true
  block11 : runRoute .coarse band11.toArray.flatten = true
  block12 : runRoute .coarse band12.toArray.flatten = true
  block13 : runRoute .coarse band13.toArray.flatten = true
  block14 : runRoute .coarse band14.toArray.flatten = true
  block15 : runRoute .coarse band15.toArray.flatten = true
  block16 : runRoute .coarse band16.toArray.flatten = true
  block17 : runRoute .coarse band17.toArray.flatten = true
  block18 : runRoute .coarse band18.toArray.flatten = true
  block19 : runRoute .coarse band19.toArray.flatten = true
  block20 : runRoute .coarse band20.toArray.flatten = true
  focus : runRoute .focus canonicalMasks = true
  medium : runRoute .medium canonicalMasks = true
  fine : runRoute .fine canonicalMasks = true
  mixed : runRoute .mixed canonicalMasks = true
  extra : runRoute .extra canonicalMasks = true

theorem CaseChecks.results (h : CaseChecks) : ∀ m ∈ canonicalMasks, Result m := by
  apply of_batches
  · intro b hb
    simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h.block00
    · exact h.block01
    · exact h.block02
    · exact h.block03
    · exact h.block04
    · exact h.block05
    · exact h.block06
    · exact h.block07
    · exact h.block08
    · exact h.block09
    · exact h.block10
    · exact h.block11
    · exact h.block12
    · exact h.block13
    · exact h.block14
    · exact h.block15
    · exact h.block16
    · exact h.block17
    · exact h.block18
    · exact h.block19
    · exact h.block20
  · intro k hk
    cases k with
    | coarse => exact (hk rfl).elim
    | focus => exact h.focus
    | medium => exact h.medium
    | fine => exact h.fine
    | mixed => exact h.mixed
    | extra => exact h.extra

structure Checks : Prop where
  cases : CaseChecks
  bridge : bridgeTest = true

theorem Checks.results (h : Checks) : ∀ m ∈ canonicalMasks, Result m := h.cases.results

theorem Checks.refinement (h : Checks) : BridgeResult := bridge_sound h.bridge

end Sq28.Discrete
