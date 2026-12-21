import Sq28.Global.Spin

/-! Normalize integer rays and check both endpoint indices, including the
quarter-turn change of scale and the wrap back to the first quadrant. -/
noncomputable section
namespace Sq28.Global
open Sq28.Discrete (Ray Grid)

def leftId (g : Grid) (a k : ℕ) := a + k*g.K
def rightId (g : Grid) (a k : ℕ) := (a+1 + k*g.K) % (4*g.K)
def lengthR (n : Ray) : ℝ := n.len

structure Endpoint (g : Grid) (a j : ℕ) (v : V) : Prop where
  lt : j < 4*g.K
  inc : g.incident a j = true
  eq : vec (g.ray j).d = lengthR (g.ray j) • v

namespace Good
variable {g : Grid} (G : Good g)
include G

theorem base_pos (a : ℕ) : 0 < lengthR (g.base a) := by
  have h := G.qpos
  simp only [lengthR,Grid.base,Int.cast_add,Int.cast_mul]
  exact add_pos_of_pos_of_nonneg (mul_pos h h) (mul_self_nonneg _)

theorem base_eq (a : ℕ) :
    vec (g.base a).d = lengthR (g.base a) • boundary g a := by
  have h := G.qpos
  ext <;> simp only [vec,Grid.base,lengthR,boundary,dir,angle,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul, Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_ofNat] <;> field_simp

theorem ray_pos (j : ℕ) : 0 < lengthR (g.ray j) := G.base_pos _

theorem ray_eq (j : ℕ) : vec (g.ray j).d = lengthR (g.ray j) •
    spin (j/g.K) (boundary g (j%g.K)) := by
  simp only [lengthR,Grid.ray,Ray.rotate,spin_vec]
  rw [G.base_eq,spin_smul]
  rfl

omit G in
theorem left_small {a k : ℕ} (ha : a < g.K) (hk : k < 4) :
    a + k*g.K < 4*g.K := by
  have h : (k+1)*g.K ≤ 4*g.K := Nat.mul_le_mul_right g.K hk
  rw [Nat.add_mul,one_mul] at h
  omega

theorem indexed_ray {a : ℕ} (ha : a < g.K) (k : ℕ) :
    vec (g.ray (a+k*g.K)).d =
      lengthR (g.ray (a+k*g.K)) • spin k (boundary g a) := by
  rw [G.ray_eq,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ha,
    Nat.add_mul_div_right _ _ G.K,Nat.div_eq_of_lt ha,zero_add]

theorem left {a k : ℕ} (ha : a < g.K) (hk : k < 4) :
    Endpoint g a (leftId g a k) (spin k (boundary g a)) := by
  refine ⟨left_small ha hk,?_,G.indexed_ray ha k⟩
  simp [Grid.incident,leftId,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ha]

theorem right {a k : ℕ} (ha : a < g.K) (hk : k < 4) :
    Endpoint g a (rightId g a k) (spin k (boundary g (a+1))) := by
  have kp := G.K
  refine ⟨Nat.mod_lt _ (by omega),?_,?_⟩
  · have h : g.K ∣ 4*g.K := dvd_mul_left _ _
    simp [Grid.incident,rightId,Nat.mod_mod_of_dvd _ h,Nat.add_mul_mod_self_right]
  · rcases lt_or_eq_of_le (show a+1 ≤ g.K from ha) with h|h
    · rw [rightId,Nat.mod_eq_of_lt (left_small h hk)]
      exact G.indexed_ray h k
    have axis : boundary g (a+1) = J (boundary g 0) := by
      rw [h,boundary,boundary,G.angle_one,G.angle_zero]
      ext <;> norm_num [dir,J]
    rw [axis,spin_step _ hk]
    have eq : a+1+k*g.K = 0+(k+1)*g.K := by rw [h,Nat.add_mul,one_mul]; omega
    unfold rightId
    rw [eq]
    rcases lt_or_eq_of_le (show k+1 ≤ 4 from hk) with k'|k'
    · rw [Nat.mod_eq_of_lt (left_small kp k')]
      exact G.indexed_ray kp _
    · rw [k',zero_add,Nat.mod_self]
      simpa [spin] using G.indexed_ray kp 0

end Good
end Sq28.Global
