module
public import WindowTransfer

@[expose] public section

/-! Delete proved masks at known positions. Splitting by row avoids a large
Boolean membership test at every deletion. Duplicate or missing list entries
cannot change the original universal quantifier. -/
namespace Kernel28.Peel128
open Sq28.Discrete

def Step (a b : List ℕ) :=
  ∀ m ∈ a, m ∈ b ∨ Blocked (enabled m)

theorem nil : Step [] [] := by
  intro m hm
  cases hm

theorem keep {a b : List ℕ} (i : ℕ) (p : Step a b) :
    Step (i::a) (i::b) := by
  intro m hm
  rcases List.mem_cons.mp hm with rfl|h
  · exact Or.inl List.mem_cons_self
  · exact (p m h).imp_left (List.mem_cons_of_mem i)

theorem erase {a b : List ℕ} {i : ℕ} (h : Blocked (enabled i)) (p : Step a b) :
    Step (i::a) b := by
  intro m hm
  rcases List.mem_cons.mp hm with rfl|ht
  · exact Or.inr h
  · exact p m ht

theorem append {a b c d : List ℕ} (p : Step a b) (q : Step c d) :
    Step (a++c) (b++d) := by
  intro m hm
  rcases List.mem_append.mp hm with h|h
  · exact (p m h).imp_left (List.mem_append_left d)
  · exact (q m h).imp_left (List.mem_append_right b)

theorem step {xs ys : List (Array ℕ)} {a b : Array ℕ}
    (p : Step a.toList b.toList)
    (q : Step xs.toArray.flatten.toList ys.toArray.flatten.toList) :
    Step (a::xs).toArray.flatten.toList (b::ys).toArray.flatten.toList := by
  simp only [Array.toList_flatten,List.map_cons,List.flatten_cons] at q ⊢
  exact append p q

theorem endRows : Step ([] : List (Array ℕ)).toArray.flatten.toList
    ([] : List (Array ℕ)).toArray.flatten.toList := by
  simp [Step]

#print axioms nil
#print axioms keep
#print axioms erase
#print axioms append
#print axioms step
#print axioms endRows
end Kernel28.Peel128
