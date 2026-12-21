import Sq28.Global.Rays

/-! The support of a fixed square is linear throughout any cone with no
square axis strictly between the boundary rays. Touching an endpoint is fine. -/
noncomputable section
namespace Sq28.Global
open Sq28.Discrete (Grid)

theorem width_comm (u n : V) : width u n = width n u := by
  rw [width,width,dot_comm n u,dot_comm n (J u),dot_J,abs_neg]

theorem width_nonneg (u n : V) : 0 ≤ width u n := by unfold width; positivity

theorem width_lower {u n : V} (hu : dot u u = 1) (hn : dot n n = 1) :
    1/2 ≤ width u n := by
  have l := dot_expand hu n n
  rw [hn] at l
  have r : |dot u n|^2 + |dot (J u) n|^2 = 1 := by
    rw [sq_abs,sq_abs,pow_two,pow_two]
    exact l.symm
  rw [width,dot_comm n u,dot_comm n (J u)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  nlinarith only [r,abs_nonneg (dot u n),abs_nonneg (dot (J u) n),
    mul_nonneg (abs_nonneg (dot u n)) (abs_nonneg (dot (J u) n))]

theorem dir_turn_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    0 ≤ dot (J (dir x)) (dir y) := by
  have h : 0 ≤ y := hx.trans hy
  have d : dot (J (dir x)) (dir y) = 2*(y-x)*(1+x*y)/((1+x^2)*(1+y^2)) := by
    simp only [J,dir,dot]
    field_simp
    ring
  rw [d]
  have e := sub_nonneg.mpr hy
  positivity

theorem dir_turn_nonpos {x y : ℝ} (hy : 0 ≤ y) (h : y ≤ x) :
    dot (J (dir x)) (dir y) ≤ 0 := by
  rw [dot_J,dot_comm,neg_nonpos]
  exact dir_turn_nonneg hy h

theorem first_dot {x y : V} (hx : first x) (hy : first y) : 0 ≤ dot x y :=
  add_nonneg (mul_nonneg hx.1 hy.1) (mul_nonneg hx.2 hy.2)

private theorem blend_abs {u v w z : V} {γ : ℝ} (b : Blend u v w γ)
    (s : (0 ≤ dot v z ∧ 0 ≤ dot w z) ∨ (dot v z ≤ 0 ∧ dot w z ≤ 0)) :
    |dot u z| = b.a*|dot v z| + b.b*|dot w z| := by
  rw [b.proj]
  rcases s with h|h
  · rw [abs_of_nonneg h.1,abs_of_nonneg h.2,abs_of_nonneg
      (add_nonneg (mul_nonneg b.a0 h.1) (mul_nonneg b.b0 h.2))]
  · rw [abs_of_nonpos h.1,abs_of_nonpos h.2,abs_of_nonpos
      (add_nonpos (mul_nonpos_of_nonneg_of_nonpos b.a0 h.1)
        (mul_nonpos_of_nonneg_of_nonpos b.b0 h.2))]
    ring

theorem width_linear {g : Grid} (G : Good g) {a : ℕ} (ha : a < g.K)
    {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1)
    (out : y ≤ angle g a ∨ angle g (a+1) ≤ y)
    {u : V} {γ : ℝ} (b : Blend u (boundary g a) (boundary g (a+1)) γ) :
    width (dir y) u = b.a*width (dir y) (boundary g a) +
      b.b*width (dir y) (boundary g (a+1)) := by
  have l := G.bounds ha.le
  have r := G.bounds ha
  have p := dir_first hy hy'
  have hx := blend_abs b (z:=dir y) (.inl
    ⟨first_dot (dir_first l.1 l.2) p,first_dot (dir_first r.1 r.2) p⟩)
  have hz : |dot u (J (dir y))| = b.a * |dot (boundary g a) (J (dir y))| +
      b.b * |dot (boundary g (a+1)) (J (dir y))| := by
    apply blend_abs b
    rw [dot_comm (boundary g a),dot_comm (boundary g (a+1))]
    rcases out with h|h
    · exact .inl ⟨dir_turn_nonneg hy h,dir_turn_nonneg hy (h.trans (G.strict ha).le)⟩
    · exact .inr ⟨dir_turn_nonpos l.1 ((G.strict ha).le.trans h),dir_turn_nonpos r.1 h⟩
  unfold width
  rw [hx,hz]
  ring

theorem different_bins {g : Grid} (G : Good g) {a d : ℕ} (ha : a < g.K) (ne : a ≠ d)
    {u v : V} (hd : InCell g d v) {γ : ℝ}
    (b : Blend u (boundary g a) (boundary g (a+1)) γ) (k : ℕ) :
    width v (spin k u) = b.a*width v (spin k (boundary g a)) +
      b.b*width v (spin k (boundary g (a+1))) := by
  obtain ⟨x,hx,hx',e⟩ := hd.param
  simp only [spin_width,e]
  apply width_linear G ha ((G.bounds hd.bin.le).1.trans hx) (hx'.trans (G.bounds hd.bin).2) _ b
  rcases lt_or_gt_of_ne ne with h|h
  · exact Or.inr ((G.mono h hd.bin.le).trans hx)
  · exact Or.inl (hx'.trans (G.mono h ha.le))

end Sq28.Global
