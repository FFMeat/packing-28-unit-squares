import Sq28.Global.Initial

/-! A genuine center satisfies the constraints induced by the marker inside
its own tile and by each marker owned by another tile. -/
noncomputable section
namespace Sq28.Global
open Sq28.Discrete (Grid Hits Plane)

theorem outside_radius {x : Tile} {j : Label} (hu : x.unit)
    (out : ¬ x.inner (physical j)) : 2000000 ≤ score x j := by
  by_contra! e
  have aux (v : V) (f : |dot v (center x - vec (point j))| < 2000000) :
      |dot v (physical j - x.z)| < 1/2 := by
    rw [center,dot_sub,dot_smul,abs_lt] at f
    rw [physical,dot_sub,dot_smul,abs_lt]
    constructor <;> linarith only [f.1,f.2]
  exact out ((inner_proj hu _).mpr ⟨aux _ (max_lt_iff.mp e).1,aux _ (max_lt_iff.mp e).2⟩)

theorem mem_ends {g : Grid} {a k j : ℕ}
    (hj : j = leftId g a k ∨ j = rightId g a k) :
    g.ray j ∈ g.ends a k := by
  rcases hj with rfl|rfl <;> simp [Grid.ends,leftId,rightId]

theorem Endpoint.own {g : Grid} {a k j : ℕ} {n z : V} {m : Z2}
    (e : Endpoint g a j n) (hj : j = leftId g a k ∨ j = rightId g a k)
    (G : Good g) (h : -1998000 ≤ dot n (z-vec m)) : Hits (g.own m a k) z := by
  refine ⟨_,List.mem_map.mpr ⟨g.ray j,mem_ends hj,rfl⟩,?_⟩
  rw [dot_sub] at h
  change ((Discrete.ip (g.ray j).d m - 1998000*(g.ray j).len : ℤ):ℝ) ≤
    dot (vec (g.ray j).d) z
  rw [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,dot_vec,e.eq,smul_dot,smul_dot]
  have t := mul_le_mul_of_nonneg_left h (G.ray_pos j).le
  unfold lengthR at t ⊢
  linarith only [t]

theorem Endpoint.ban {g : Grid} {a k j : ℕ} {n z : V} {p : Z2}
    (e : Endpoint g a j n) (hj : j = leftId g a k ∨ j = rightId g a k)
    (G : Good g) (hk : k < 4) (h : 2000000*gamma g a ≤ dot n (z-vec p)) :
    Hits (g.ban p a) z := by
  have mem : j ∈ [a+k*g.K,(a+1+k*g.K) % (4*g.K)] := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false,leftId,rightId] using hj
  refine ⟨_,List.mem_flatMap.mpr ⟨k,List.mem_range.mpr hk,
    List.mem_map.mpr ⟨j,mem,rfl⟩⟩,?_⟩
  rw [dot_sub] at h
  change ((Discrete.ip (g.ray j).d p + g.width a j : ℤ):ℝ) ≤ dot (vec (g.ray j).d) z
  rw [Int.cast_add,dot_vec,e.eq,smul_dot,smul_dot]
  linarith only [mul_le_mul_of_nonneg_left h (G.ray_pos j).le,G.width_incident e.inc]

namespace Good
variable {g : Grid} (G : Good g)
include G

theorem own {a k : ℕ} {u z : V} {m : Z2} (h : InCell g a u)
    (hk : k < 4) (hs : boxNorm u (z-vec m) ≤ 1998000) : Hits (g.own m a k) z := by
  obtain ⟨b⟩ := G.blend h
  rw [← axisBox (spin_axis k u)] at hs
  have bd := (abs_le.mp (inBox_iff.mpr hs).1).1
  rw [spin_proj b] at bd
  have hh : b.a * (-1998000) + b.b * (-1998000) ≤ (-1998000 : ℝ) := by
    linarith only [b.lo]
  rcases b.either (hh.trans bd) with l|r
  · exact (G.left h.bin hk).own (.inl rfl) G l
  · exact (G.right h.bin hk).own (.inr rfl) G r

theorem ban {a : ℕ} {u z : V} {p : Z2} (h : InCell g a u)
    (hs : 2000000 ≤ boxNorm u (z-vec p)) : Hits (g.ban p a) z := by
  obtain ⟨b⟩ := G.blend h
  obtain ⟨k,hk,eq⟩ := max_spin u (z-vec p)
  rw [eq,spin_proj b] at hs
  have hh : b.a*(2000000*gamma g a)+b.b*(2000000*gamma g a) ≤ 2000000 := by
    linarith only [b.hi]
  rcases b.either (hh.trans hs) with l|r
  · exact (G.left h.bin hk).ban (.inl rfl) G hk l
  · exact (G.right h.bin hk).ban (.inr rfl) G hk r

end Good
end Sq28.Global
