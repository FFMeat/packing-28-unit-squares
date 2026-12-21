import Sq28.Global.Owned

/-! A closest marker can be tied. The relative turn 0 can be omitted from
a nearest-marker disjunction only after strict positivity at both ends. -/
noncomputable section
namespace Sq28.Global
open Sq28.Discrete (Grid Hits)

theorem Endpoint.positive {g : Grid} {a k j : ℕ} {n : V} {m p : Z2}
    (e : Endpoint g a j n) (hj : j = leftId g a k ∨ j = rightId g a k)
    (G : Good g) (h : g.useNearest m p a k = true) : 0 < dot n (vec m - vec p) := by
  have hd : 0 < Discrete.ip (g.ray j).d (m-p) :=
    of_decide_eq_true (List.all_eq_true.mp h _ (mem_ends hj))
  have t := (Int.cast_pos (R:=ℝ)).mpr hd
  rw [dot_vec,e.eq,vec_sub,smul_dot] at t
  exact pos_of_mul_pos_right t (G.ray_pos j).le

theorem Endpoint.near {g : Grid} {a k j r : ℕ} {n z : V} {m p : Z2}
    (e : Endpoint g a j n) (hj : j = leftId g a k ∨ j = rightId g a k)
    (G : Good g) (hr : r ∈ [1,2,3])
    (h : dot n (vec m-z) ≤ dot (spin r n) (vec p-z)) : Hits (g.nearest m p a k) z := by
  refine ⟨_,List.mem_flatMap.mpr ⟨g.ray j,mem_ends hj,
    List.mem_map.mpr ⟨r,hr,rfl⟩⟩,?_⟩
  let d := (g.ray j).d
  change ((Discrete.ip d m - Discrete.ip (Discrete.rot r d) p : ℤ) : ℝ) ≤
    dot (vec (d-Discrete.rot r d)) z
  dsimp only [d]
  rw [Int.cast_sub,dot_vec,dot_vec,vec_sub,spin_vec,e.eq,spin_smul,sub_dot,
    smul_dot,smul_dot,smul_dot,smul_dot]
  rw [dot_sub,dot_sub] at h
  linarith only [mul_le_mul_of_nonneg_left h (G.ray_pos j).le]

private theorem relative {m p : Z2} {n z : V}
    (cmp : boxNorm n (z-vec m) ≤ boxNorm n (z-vec p))
    (sgn : 0 < dot n (vec m-vec p)) :
    ∃ r ∈ [1,2,3], dot n (vec m-z) ≤ dot (spin r n) (vec p-z) := by
  rw [← box_neg _ (z-vec m),← box_neg _ (z-vec p),neg_sub,neg_sub] at cmp
  obtain ⟨r,hr,eq⟩ := max_spin n (vec p-z)
  have eq' := (one_of_spins n (vec m-z)).trans (cmp.trans_eq eq)
  have nz : r ≠ 0 := by
    rintro rfl
    change dot n (vec m-z) ≤ dot n (vec p-z) at eq'
    rw [dot_sub,dot_sub] at eq'
    rw [dot_sub] at sgn
    linarith only [eq',sgn]
  exact ⟨r,by simp only [List.mem_cons,List.not_mem_nil]; omega,eq'⟩

namespace Good
variable {g : Grid} (G : Good g)
include G

theorem nearest {a k : ℕ} {u z : V} {m p : Z2} (h : InCell g a u) (hk : k < 4)
    (cmp : boxNorm u (z-vec m) ≤ boxNorm u (z-vec p))
    (use : g.useNearest m p a k = true) : Hits (g.nearest m p a k) z := by
  obtain ⟨b⟩ := G.blend h
  have L := G.left h.bin hk
  have R := G.right h.bin hk
  have aux : 0 < dot (spin k u) (vec m-vec p) := by
    rw [spin_proj b]
    have l := L.positive (.inl rfl) G use
    have r := R.positive (.inr rfl) G use
    simpa only [mul_zero,add_zero] using b.strict l r
  rw [← axisBox (spin_axis k u),← axisBox (spin_axis k u) (z-vec p)] at cmp
  obtain ⟨r,hr,hx⟩ := relative cmp aux
  have rot := b.spinBy k
  rw [rot.proj,spin_proj rot] at hx
  rcases rot.either hx with l|r'
  · exact L.near (.inl rfl) G hr l
  · exact R.near (.inr rfl) G hr r'

end Good
end Sq28.Global
