import Sq28.Global.Width
import Sq28.Axes

/-! Pairwise separation is witnessed at one of the endpoints of the cone
of the separating tile. We retain the direction of the center difference. -/
noncomputable section
namespace Sq28.Global
open Sq28.Discrete (Grid Pose Pair)

def demand (g : Grid) (a d : ℕ) (v n : V) : ℝ :=
  2000000 * gamma g a +
    if a = d then 2000000 * gamma g a else 4000000 * width v n

def HasRay (g : Grid) (a d : ℕ) (z : V) : Prop :=
  ∃ j < 4*g.K, g.incident a j = true ∧
    ((g.width a j + g.width d j : ℤ) : ℝ) ≤ dot (vec (g.ray j).d) z

namespace Good
variable {g : Grid} (G : Good g)
include G

theorem from_endpoint {a d j : ℕ} {v n z : V}
    (hv : InCell g d v) (unit : dot v v = 1) (e : Endpoint g a j n)
    (h : demand g a d v n ≤ dot n z) : HasRay g a d z := by
  refine ⟨j,e.lt,e.inc,?_⟩
  rw [Int.cast_add,e.eq,smul_dot]
  have hp := G.ray_pos j
  have owner := G.width_incident e.inc
  apply le_trans _ (mul_le_mul_of_nonneg_left h hp.le)
  unfold demand
  split
  next eq =>
    subst d
    linarith only [owner]
  next =>
    have other := G.integral_support hv unit j
    rw [e.eq,width_smul,abs_of_pos hp] at other
    linarith only [owner,other]

theorem from_axis {a d : ℕ} {u v n z : V} (hu : InCell g a u)
    (hv : InCell g d v) (un : dot u u = 1) (vn : dot v v = 1) (axis : Axis u n)
    (sep : 4000000 * (width u n + width v n) ≤ dot n z) :
    HasRay g a d z := by
  have owner := width_lower un (axis.norm un)
  have other := width_lower vn (axis.norm un)
  obtain ⟨k,hk,rfl⟩ := axis_spin axis
  obtain ⟨b⟩ := G.blend hu
  suffices mix :
      b.a * demand g a d v (spin k (boundary g a)) +
      b.b * demand g a d v (spin k (boundary g (a+1))) ≤
      b.a * dot (spin k (boundary g a)) z + b.b * dot (spin k (boundary g (a+1))) z by
    rcases b.either mix with left|right
    · exact G.from_endpoint hv vn (G.left hu.bin hk) left
    · exact G.from_endpoint hv vn (G.right hu.bin hk) right
  rw [← spin_proj]
  apply le_trans _ sep
  unfold demand
  by_cases eq : a=d
  · simp only [ite_eq_left eq]
    linarith only [owner,other,b.hi]
  · simp only [ite_eq_right eq]
    have linear := different_bins G hu.bin eq hv b k
    linarith only [owner,linear,b.hi]

theorem pair {a d : ℕ} {x y : Tile} (hx : InCell g a x.u)
    (hy : InCell g d y.u) (xu : x.unit) (yu : y.unit) (apart : Apart x y) :
    Pair g ⟨a,center x⟩ ⟨d,center y⟩ := by
  have flip : Apart y x := fun p hp hq => apart p hq hp
  obtain ⟨n,ax,sep⟩ := axis_separation yu xu flip
  have h : 4000000 * (width y.u n + width x.u n) ≤ dot n (center x - center y) := by
    rw [center,center,← smul_sub,dot_smul]
    exact mul_le_mul_of_nonneg_left sep (by norm_num)
  rcases ax with ay|ax
  · obtain ⟨j,hj,inc,hp⟩ := G.from_axis hy hx yu xu ay h
    rw [add_comm] at hp
    exact ⟨j,hj,.inr inc,hp⟩
  · rw [add_comm] at h
    obtain ⟨j,hj,inc,hp⟩ := G.from_axis hx hy xu yu ax h
    exact ⟨j,hj,.inl inc,hp⟩

end Good
end Sq28.Global
