import Sq28.DiscreteCases
import Sq28.Global.Assignment
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-! Each entry of the reduction certificate names a reflection and a specific
place in the census. An invalid address, missing bit or wrong reflection fails. -/
namespace Sq28.Global

open Sq28.Discrete (maskBlocks canonicalMasks enabled)

def flipColumn (i : ℕ) : ℕ :=
  if i < 5 then 4-i else if i < 11 then 15-i else if i < 16 then 26-i
  else if i < 21 then 36-i else if i < 27 then 47-i else 58-i

def flipId (k i : ℕ) : ℕ :=
  match k with
  | 0 => i
  | 1 => flipColumn i
  | 2 => 31-i
  | _ => 31-flipColumn i

abbrev Sym := Fin 4

theorem permuted : ∀ k : Sym, ∀ i : Label,
    flipId k i < 32 ∧ flipId k (flipId k i) = i := by decide +kernel

def perm (k : Sym) (i : Label) : Label := ⟨flipId k i,(permuted k i).1⟩

theorem perm_perm (k : Sym) (i : Label) : perm k (perm k i) = i :=
  Fin.ext (permuted k i).2

theorem perm_inj (k : Sym) : Function.Injective (perm k) :=
  (Function.LeftInverse.injective (perm_perm k))

def enabledExcept (k a b c d : ℕ) :=
  (2^32-1 : ℕ) ^^^ (2^flipId k a ||| 2^flipId k b ||| 2^flipId k c ||| 2^flipId k d)

theorem enabled_iff (k : Sym) (a b c d i : Label) :
    enabled (enabledExcept k a b c d) i = true ↔
    ¬(perm k a = i ∨ perm k b = i ∨ perm k c = i ∨ perm k d = i) := by
  simp only [enabled,enabledExcept,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
    Nat.testBit_or,Nat.testBit_two_pow, decide_eq_true i.isLt]
  simp [perm,Fin.ext_iff,and_assoc]

def indexOK (a b c d w : ℕ) : Bool :=
  match maskBlocks[w / 512]? with
  | none => false
  | some block => block[w / 4 % 128]? == some (enabledExcept (w % 4) a b c d)

/-- The high bits address an input block, the next seven bits an entry and
the low two bits a reflection. -/
theorem indexOK_sound {a b c d w : ℕ} (h : indexOK a b c d w = true) :
    ∃ k : Sym, enabledExcept k a b c d ∈ canonicalMasks := by
  unfold indexOK at h
  split at h
  · contradiction
  next block hb =>
    have hp := Array.mem_of_getElem? (eq_of_beq h)
    exact ⟨⟨w % 4,Nat.mod_lt _ (by decide)⟩,
      Array.mem_flatten.mpr ⟨block,Array.mem_of_getElem? hb,hp⟩⟩

def address (c d : ℕ) := (31-c)*(30-c)/2 + (31-d)

def testPair (a b stamp : ℕ) : Bool :=
  (List.range' (b+1) (31-(b+1))).all fun c =>
    (List.range' (c+1) (32-(c+1))).all fun d =>
      indexOK a b c d ((stamp >>> (16*address c d)) % 65536)

def PairCovered (a b : ℕ) : Prop :=
  ∀ c d : ℕ, b < c → c < d → d < 32 →
    ∃ k : Sym, enabledExcept k a b c d ∈ canonicalMasks

private theorem between {a b t : ℕ} (lo : a < b) (hi : b < t) :
    b ∈ List.range' (a+1) (t-(a+1)) := by
  apply List.mem_range'.mpr
  refine ⟨b-(a+1),by omega,?_⟩
  simp only [one_mul]
  omega

theorem pairCovered {a b stamp : ℕ} (h : testPair a b stamp = true) :
    PairCovered a b := by
  intro c d hc hd h32
  have r := List.all_eq_true.mp h c (between hc (by omega : c < 31))
  exact indexOK_sound (List.all_eq_true.mp r d (between hd h32))

def checkSlice (a lo hi : ℕ) (cert : List ℕ) : Bool :=
  (List.range' lo (hi-lo)).all fun b => testPair a b (cert[b-lo]?.getD 0)

def Slice (a lo hi : ℕ) : Prop :=
  ∀ b : ℕ, lo ≤ b → b < hi → PairCovered a b

theorem checked (a lo hi : ℕ) (cert : List ℕ) (h : checkSlice a lo hi cert = true) :
    Slice a lo hi := by
  intro b hl hh
  apply pairCovered (stamp := cert[b-lo]?.getD 0)
  apply List.all_eq_true.mp h b
  apply List.mem_range'.mpr
  exact ⟨b-lo,by omega,by simp only [one_mul]; omega⟩

theorem join_slice {a lo mid hi : ℕ} (h : Slice a lo mid) (k : Slice a mid hi) :
    Slice a lo hi := by
  intro b l r
  rcases lt_or_ge b mid with lt|ge
  · exact h b l lt
  · exact k b ge r

end Sq28.Global
