import Sq28.Global.Assignment
import Sq28.Global.Angles
import Mathlib.Tactic.IntervalCases

/-! Signed frame directions use the same indexing as the integer rules. -/
noncomputable section
namespace Sq28.Global

def spin (k : ℕ) (u : V) : V :=
  match k % 4 with
  | 0 => u
  | 1 => J u
  | 2 => -u
  | _ => -J u

theorem spin_axis (k : ℕ) (u : V) : Axis u (spin k u) := by
  unfold spin
  split <;> simp [Axis]

theorem axis_spin {u v : V} (h : Axis u v) : ∃ k < 4, v = spin k u := by
  rcases h with e|e|e|e
  · exact ⟨0,by decide,e⟩
  · exact ⟨2,by decide,e⟩
  · exact ⟨1,by decide,e⟩
  · exact ⟨3,by decide,e⟩

theorem spin_step (u : V) {k : ℕ} (hk : k < 4) :
    spin k (J u) = spin (k+1) u := by
  interval_cases k <;> norm_num [spin]

theorem spin_add (k : ℕ) (u v : V) : spin k (u+v) = spin k u + spin k v := by
  unfold spin
  split <;> simp [add_comm]

theorem spin_smul (k : ℕ) (a : ℝ) (u : V) : spin k (a • u) = a • spin k u := by
  unfold spin
  split <;> simp

theorem spin_width (k : ℕ) (u v : V) : width u (spin k v) = width u v := by
  rcases spin_axis k v with e|e|e|e <;> rw [e] <;> simp [width_J,width_neg]

theorem spin_vec (k : ℕ) (v : Z2) : vec (Discrete.rot k v) = spin k (vec v) := by
  unfold Discrete.rot spin
  generalize k % 4 = i
  split <;> simp [vec,Discrete.turn,J]

def Blend.spinBy {u v w : V} {γ : ℝ} (b : Blend u v w γ) (k : ℕ) :
    Blend (spin k u) (spin k v) (spin k w) γ where
  a := b.a
  b := b.b
  a0 := b.a0
  b0 := b.b0
  lo := b.lo
  hi := b.hi
  eq := by
    exact (congrArg (spin k) b.eq).trans (by rw [spin_add,spin_smul,spin_smul])

theorem spin_proj {u v w : V} {γ : ℝ} (b : Blend u v w γ) (k : ℕ) (x : V) :
    dot (spin k u) x = b.a * dot (spin k v) x + b.b * dot (spin k w) x :=
  (b.spinBy k).proj x

theorem one_of_spins (u x : V) : dot u x ≤ boxNorm u x :=
  (le_abs_self _).trans (le_max_left _ _)

theorem max_spin (u x : V) : ∃ k < 4, boxNorm u x = dot (spin k u) x := by
  rcases le_total |dot (J u) x| |dot u x| with h|h
  · rw [boxNorm,max_eq_left h]
    rcases le_total 0 (dot u x) with hp|hp
    · exact ⟨0,by decide,abs_of_nonneg hp⟩
    · exact ⟨2,by decide,by rw [abs_of_nonpos hp,← neg_dot]; rfl⟩
  · rw [boxNorm,max_eq_right h]
    rcases le_total 0 (dot (J u) x) with hp|hp
    · exact ⟨1,by decide,abs_of_nonneg hp⟩
    · exact ⟨3,by decide,by rw [abs_of_nonpos hp,← neg_dot]; rfl⟩

theorem box_neg (u x : V) : boxNorm u (-x) = boxNorm u x := by simp [boxNorm]

theorem dot_vec (x y : Z2) : (Discrete.ip x y : ℝ) = dot (vec x) (vec y) := by
  simp [vec,Discrete.ip,dot]

theorem vec_sub (x y : Z2) : vec (x-y) = vec x - vec y := by
  ext <;> simp [vec]

end Sq28.Global
