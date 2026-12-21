import Sq28.Axes

/-! Squared Euclidean estimates. V has a product topology, so we keep
all radius calculations in the explicit dot product. -/
namespace Sq28

def Short (u : V) (r : ℝ) : Prop := 0 ≤ r ∧ dot u u ≤ r^2

theorem sq_le_sq_abs {x b : ℝ} (h : |x| ≤ b) : x^2 ≤ b^2 := by
  simpa using pow_le_pow_left₀ (abs_nonneg _) h 2

theorem abs_of_sq_le {x b : ℝ} (hb : 0 ≤ b) (h : x^2 ≤ b^2) : |x| ≤ b := by
  by_contra! hn
  have hh := pow_lt_pow_left₀ hn hb (by decide : (2:ℕ) ≠ 0)
  rw [sq_abs] at hh
  exact (not_lt_of_ge h) hh

namespace Short

theorem mono {u : V} {r b : ℝ} (h : Short u r) (hb : r ≤ b) : Short u b :=
  ⟨h.1.trans hb,h.2.trans (pow_le_pow_left₀ h.1 hb 2)⟩

theorem unit {u : V} (h : dot u u = 1) : Short u 1 := by
  exact ⟨zero_le_one,by rw [h,one_pow]⟩

theorem turn {u : V} {r : ℝ} (h : Short u r) : Short (J u) r :=
  ⟨h.1,by rw [dot_JJ]; exact h.2⟩

theorem neg {u : V} {r : ℝ} (h : Short u r) : Short (-u) r :=
  ⟨h.1,by rw [dot_neg,neg_dot,neg_neg]; exact h.2⟩

theorem dot_le {u v : V} {r s : ℝ} (hu : Short u r) (hv : Short v s) :
    |dot u v| ≤ r*s := by
  apply abs_of_sq_le (mul_nonneg hu.1 hv.1)
  have hn : 0 ≤ dot v v := by unfold dot; nlinarith
  have hm := mul_le_mul hu.2 hv.2 hn (sq_nonneg _)
  have hid : dot u v ^ 2 + dot u (J v) ^ 2 = dot u u * dot v v := by
    unfold dot J; ring
  rw [mul_pow]
  exact le_trans (by nlinarith only [hid, sq_nonneg (dot u (J v))]) hm

theorem add {u v : V} {r s : ℝ} (hu : Short u r) (hv : Short v s) :
    Short (u+v) (r+s) := by
  refine ⟨add_nonneg hu.1 hv.1,?_⟩
  rw [add_dot,dot_add,dot_add,dot_comm v u]
  linarith only [hu.2,hv.2, (abs_le.mp (hu.dot_le hv)).2]

theorem sub {u v : V} {r s : ℝ} (hu : Short u r) (hv : Short v s) :
    Short (u-v) (r+s) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

theorem from_coordinates {u : V} {h : ℝ} (hn : 0 ≤ h) (hx : |u.1| ≤ h) (hy : |u.2| ≤ h) :
    Short u (1415/1000*h) := by
  refine ⟨by positivity,?_⟩
  unfold dot
  nlinarith only [sq_le_sq_abs hx,sq_le_sq_abs hy,sq_nonneg h]

end Short

theorem tile_radius {a : Tile} {p : V} (ha : a.unit) (hp : a.closed p) :
    Short (p-a.z) (708/1000) := by
  obtain ⟨h₁,h₂⟩ := (closed_proj ha p).mp hp
  refine ⟨by norm_num,?_⟩
  rw [dot_expand ha]
  nlinarith only [sq_le_sq_abs h₁,sq_le_sq_abs h₂]

theorem enclosed_diameter {a b : Tile} {p x y : V} (ha : a.unit) (hb : b.unit)
    (pa : a.closed p) (pb : b.closed p) (hx : a.closed x) (hy : b.closed y) :
    Short (y-x) 3 := by
  have h₁ := (tile_radius hb hy).sub (tile_radius hb pb)
  have h₂ := (tile_radius ha hx).sub (tile_radius ha pa)
  have h := h₁.sub h₂
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at h
  exact h.mono (by norm_num)

end Sq28
