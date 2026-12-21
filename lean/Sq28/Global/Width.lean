import Sq28.Global.Support

/-! Integer lower widths. Division of the integer numerators occurs only
before converting to reals. All length factors are strictly positive. -/
noncomputable section
namespace Sq28.Global
open Sq28.Discrete (Grid Ray axialWidth)

theorem round_down (n d : ℤ) (hd : 0 < (d:ℝ)) :
    ((n / d : ℤ) : ℝ) * d ≤ n := by
  rw [← Int.cast_mul]
  exact Int.cast_le.mpr (Int.ediv_mul_le n (ne_of_gt (Int.cast_pos.mp hd)))

theorem det_vec (x y : Z2) :
    (Discrete.det x y : ℝ) = dot (J (vec x)) (vec y) := by
  simp [Discrete.det,vec,J,dot]
  ring

theorem gamma_le (g : Grid) (a : ℕ) : gamma g a ≤ 1 :=
  sub_le_self _ (div_nonneg (sq_nonneg _) (by norm_num))

namespace Good
variable {g : Grid} (G : Good g)
include G

theorem width_incident {a j : ℕ} (h : g.incident a j = true) :
    (g.width a j : ℝ) ≤ 2000000 * lengthR (g.ray j) * gamma g a := by
  have hq := G.qpos
  have hd : 0 < ((2*g.q*g.q : ℤ) : ℝ) := by push_cast; positivity
  rw [Grid.width,ite_eq_left h]
  apply le_of_mul_le_mul_right _ hd
  refine (round_down _ _ hd).trans (le_of_eq ?_)
  unfold lengthR gamma discount angle
  push_cast
  field_simp

theorem width_at_base (a : ℕ) (w : Ray) :
    (axialWidth (g.base a) w : ℝ) ≤ 4000000 * width (boundary g a) (vec w.d) := by
  have h := G.base_pos a
  unfold axialWidth
  apply le_of_mul_le_mul_right _ h
  refine (round_down _ _ h).trans (le_of_eq ?_)
  simp only [Int.cast_mul,Int.cast_add,Int.cast_abs,Int.cast_ofNat,dot_vec,det_vec,G.base_eq,
    J_smul,smul_dot,abs_mul,abs_of_pos h]
  rw [width,dot_comm (vec w.d),dot_comm (vec w.d)]
  ring

theorem boundary_support {u : V} {a : ℕ} (h : InCell g a u) {j : ℕ} (hj : j ≤ g.K) :
    min (width (boundary g a) (boundary g j)) (width (boundary g (a+1)) (boundary g j))
      ≤ width u (boundary g j) := by
  obtain ⟨b⟩ := G.blend h
  have hy := G.bounds hj
  have out : angle g j ≤ angle g a ∨ angle g (a+1) ≤ angle g j := by
    rcases le_or_gt j a with lt|gt
    · exact .inl (G.mono lt h.bin.le)
    · exact .inr (G.mono gt hj)
  rw [width_comm u, width_comm (boundary g a), width_comm (boundary g (a+1))]
  exact (b.min_le (width_nonneg _ _) (width_nonneg _ _)).trans_eq
    (width_linear G h.bin hy.1 hy.2 out b).symm

theorem integral_support {u : V} {a : ℕ} (h : InCell g a u)
    (unit : dot u u = 1) (j : ℕ) :
    (g.width a j : ℝ) ≤ 4000000 * width u (vec (g.ray j).d) := by
  have hp := G.ray_pos j
  have hj := Nat.mod_lt j G.K
  by_cases inc : g.incident a j = true
  · apply (G.width_incident inc).trans
    rw [G.ray_eq,width_smul,abs_of_pos hp,spin_width]
    have hw := width_lower unit (dir_unit (angle g (j % g.K)))
    change 1/2 ≤ width u (boundary g (j % g.K)) at hw
    linarith only [mul_le_mul_of_nonneg_left hw hp.le,
      mul_le_mul_of_nonneg_left (gamma_le g a) hp.le]
  rw [Grid.width,ite_eq_right inc]
  have ax (i : ℕ) := G.width_at_base i (g.ray j)
  have hmin := G.boundary_support h hj.le
  have low := (Int.cast_le (R:=ℝ)).mpr (min_le_left
    (axialWidth (g.base a) (g.ray j)) (axialWidth (g.base (a+1)) (g.ray j)))
  have high := (Int.cast_le (R:=ℝ)).mpr (min_le_right
    (axialWidth (g.base a) (g.ray j)) (axialWidth (g.base (a+1)) (g.ray j)))
  rcases min_le_iff.mp hmin with e|e
  · refine (low.trans (ax _)).trans ?_
    rw [G.ray_eq,width_smul,width_smul,spin_width,spin_width]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e (abs_nonneg _)) (by norm_num)
  · refine (high.trans (ax _)).trans ?_
    rw [G.ray_eq,width_smul,width_smul,spin_width,spin_width]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e (abs_nonneg _)) (by norm_num)

end Good
end Sq28.Global
