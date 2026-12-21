import Sq28.Global.Width
import Sq28.Global.Mirror

/-! The initial box includes both the wall constraint and the maximum
coordinate displacement permitted by ownership of the named mark. -/
noncomputable section
namespace Sq28.Global
open Sq28.Discrete (Grid Ray wall)

theorem own_radius {u z : V} (hu : dot u u = 1) (h : boxNorm u z ≤ 1998000) :
    |z.1| ≤ 2840000 ∧ |z.2| ≤ 2840000 := by
  obtain ⟨a,b⟩ := inBox_iff.mpr h
  have a' := pow_le_pow_left₀ (abs_nonneg _) a 2
  have b' := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs] at a' b'
  have hs : dot z z ≤ (2840000:ℝ)^2 := by
    rw [dot_expand hu]
    nlinarith only [a',b']
  constructor
  · simpa using proj_bound (u:=ex) (by simp [ex,dot]) (by norm_num) hs
  · simpa using proj_bound (u:=ey) (by simp [ey,dot]) (by norm_num) hs

def sums (z : V) := z.1 + z.2

namespace Good
variable {g : Grid} (G : Good g)
include G

theorem round_wall (a : ℕ) :
    11648900 - 2000000 * sums (boundary g a) ≤ (wall (g.base a) : ℝ) := by
  have hp := G.base_pos a
  unfold wall
  rw [Int.cast_sub,Int.cast_ofNat]
  apply sub_le_sub_left
  apply le_of_mul_le_mul_right _ hp
  refine (round_down _ _ hp).trans (le_of_eq ?_)
  have e := congrArg sums (G.base_eq a)
  simp only [sums,vec,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at e
  rw [Int.cast_mul,Int.cast_add,Int.cast_ofNat,e,sums]
  ring

theorem sums_bound {a : ℕ} {u : V} (h : InCell g a u) :
    min (sums (boundary g a)) (sums (boundary g (a+1))) ≤ sums u := by
  obtain ⟨b⟩ := G.blend h
  have l := G.bounds h.bin.le
  have r := G.bounds h.bin
  have hl := dir_first l.1 l.2
  have hr := dir_first r.1 r.2
  refine (b.min_le (add_nonneg hl.1 hl.2) (add_nonneg hr.1 hr.2)).trans_eq ?_
  change b.a*sums (boundary g a)+b.b*sums (boundary g (a+1)) = sums u
  refine Eq.trans ?_ (congrArg sums b.eq).symm
  simp only [sums,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem outer_wall {a : ℕ} {u : V} (h : InCell g a u) {z : ℝ}
    (hz : |z| + 2000000 * sums u ≤ 11648900) :
    |z| ≤ ((max (wall (g.base a)) (wall (g.base (a+1))) : ℤ) : ℝ) := by
  have hh := G.sums_bound h
  rcases min_le_iff.mp hh with l|r
  · exact le_trans (by linarith only [hz,l,G.round_wall a]) (Int.cast_le.mpr (le_max_left _ _))
  · exact le_trans (by linarith only [hz,r,G.round_wall (a+1)]) (Int.cast_le.mpr (le_max_right _ _))

theorem initial {a : ℕ} {i : Label} {x : Tile} {L : ℝ} (hu : x.unit)
    (hf : x.fits L) (hL : L ≤ board) (ho : first x.u) (h : InCell g a x.u)
    (own : Owns x i) : (g.initial (Discrete.marks i) a).Has (center x) := by
  obtain ⟨hx,hy⟩ := wall_box hf ho hL
  have ax := abs_le.mp (G.outer_wall h (z := (center x).1) hx)
  have ay := abs_le.mp (G.outer_wall h (z := (center x).2) hy)
  have r := own_radius hu (z:=center x - vec (point i)) own.1
  simp only [Prod.fst_sub,Prod.snd_sub,vec,abs_le] at r
  rw [marker_table]
  simp only [Grid.initial,Discrete.Box.Has,Int.cast_max,Int.cast_min,Int.cast_neg,Int.cast_add,
    Int.cast_sub,Int.cast_ofNat,max_le_iff,le_min_iff]
  simp only [Int.cast_max] at ax ay
  exact ⟨⟨ax.1,by linarith only [r.1]⟩,⟨ax.2,by linarith only [r.1]⟩,
    ⟨ay.1,by linarith only [r.2]⟩,⟨ay.2,by linarith only [r.2]⟩⟩

end Good
end Sq28.Global
