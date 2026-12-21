import Sq28.Tilt

namespace Sq28.Original
open Set

-- A complete shared edge belongs to both closed unit squares.
example (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
    (1,y) ∈ square (0,0) 0 ∩ square (1,0) 0 := by
  refine ⟨⟨(1,y),⟨?_,hy⟩,?_⟩,⟨(0,y),⟨?_,hy⟩,?_⟩⟩ <;> simp [place]

-- Sharing this edge is allowed at every translation.
example (x y : ℝ) : Disjoint (interior (square (x,y) 0)) (interior (square (x+1,y) 0)) := by
  rw [interior_square,interior_square]
  apply Set.disjoint_left.mpr
  rintro p ⟨⟨a,b⟩,⟨⟨_,ha⟩,_⟩,rfl⟩ ⟨⟨c,d⟩,⟨⟨hc,_⟩,_⟩,he⟩
  have eq := congrArg Prod.fst he
  simp [place] at eq
  linarith

-- A smaller shift in the open range (0,1) gives an actual overlap.
example (r : ℝ) (hr : 0 < r) (hu : r < 1) :
    ¬ Disjoint (interior (square (0,0) 0)) (interior (square (r,0) 0)) := by
  rw [interior_square,interior_square]
  intro h
  have a : (1+r)/2 ∈ Ioo (0:ℝ) 1 := by constructor <;> linarith
  have b : (1-r)/2 ∈ Ioo (0:ℝ) 1 := by constructor <;> linarith
  have c : (1:ℝ)/2 ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have mem : ((1+r)/2,1/2) ∈ place (0,0) 0 '' (Ioo 0 1 ×ˢ Ioo 0 1) :=
    ⟨((1+r)/2,1/2),⟨a,c⟩,by simp [place]⟩
  exact Set.disjoint_left.mp h mem ⟨((1-r)/2,1/2),⟨b,c⟩,by simp [place]; ring⟩

example : tilt (Real.pi/4) = Real.pi/4 := by
  have h : |Real.pi/4| = Real.pi/4 := abs_of_pos (by positivity)
  exact (tilt_quarter h.le).trans h

example (n : ℤ) : tilt (n*(Real.pi/2)) = 0 := by
  rw [tilt_periodic.int_mul_eq]
  simp [tilt,inclination,axis]

end Sq28.Original
