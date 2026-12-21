import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Closed tiles are images of [-1/2,1/2]², with the same map on the open
box for their interiors. Board coordinates are centered at the origin. -/
noncomputable section
namespace Sq28
abbrev V := ℝ × ℝ

def dot (u v : V) := u.1 * v.1 + u.2 * v.2
def J (v : V) : V := (-v.2, v.1)
def ex : V := (1,0)
def ey : V := (0,1)

@[simp] theorem J_J (v : V) : J (J v) = -v := by ext <;> simp [J]
@[simp] theorem J_zero : J 0 = 0 := by ext <;> simp [J]
@[simp] theorem J_neg (v : V) : J (-v) = -J v := by ext <;> simp [J]
@[simp] theorem J_add (v w : V) : J (v+w) = J v + J w := by
  ext <;> simp [J]; ring
@[simp] theorem J_sub (v w : V) : J (v-w) = J v - J w := by
  ext <;> simp [J]; ring
@[simp] theorem J_smul (a : ℝ) (v : V) : J (a • v) = a • J v := by
  ext <;> simp [J]
@[simp] theorem dot_J_left (v : V) : dot (J v) v = 0 := by unfold dot J; ring
@[simp] theorem dot_J_right (v : V) : dot v (J v) = 0 := by unfold dot J; ring
@[simp] theorem dot_JJ (u v : V) : dot (J u) (J v) = dot u v := by unfold dot J; ring
@[simp] theorem dot_zero (v : V) : dot v 0 = 0 := by simp [dot]
@[simp] theorem zero_dot (v : V) : dot 0 v = 0 := by simp [dot]
@[simp] theorem ex_dot (v : V) : dot ex v = v.1 := by simp [dot,ex]
@[simp] theorem ey_dot (v : V) : dot ey v = v.2 := by simp [dot,ey]
@[simp] theorem dot_neg (v w : V) : dot v (-w) = - dot v w := by simp [dot]; ring
@[simp] theorem neg_dot (v w : V) : dot (-v) w = - dot v w := by simp [dot]; ring
@[simp] theorem dot_add (v w u : V) : dot v (w+u) = dot v w + dot v u := by
  simp [dot]; ring
@[simp] theorem add_dot (v w u : V) : dot (v+w) u = dot v u + dot w u := by
  simp [dot]; ring
@[simp] theorem dot_sub (v w u : V) : dot v (w-u) = dot v w - dot v u := by
  simp [dot]; ring
@[simp] theorem sub_dot (v w u : V) : dot (v-w) u = dot v u - dot w u := by
  simp [dot]; ring
@[simp] theorem dot_smul (v w : V) (a : ℝ) : dot v (a • w) = a * dot v w := by
  simp [dot]; ring
@[simp] theorem smul_dot (v w : V) (a : ℝ) : dot (a • v) w = a * dot v w := by
  simp [dot]; ring

theorem dot_comm (v w : V) : dot v w = dot w v := by unfold dot; ring

theorem dot_J (v w : V) : dot (J v) w = -dot v (J w) := by unfold dot J; ring

theorem decomp {u : V} (hu : dot u u = 1) (p : V) :
    dot u p • u + dot (J u) p • J u = p := by
  unfold dot at hu
  ext
  · simp [dot,J]; linear_combination p.1 * hu
  · simp [dot,J]; linear_combination p.2 * hu

theorem dot_expand {u : V} (hu : dot u u = 1) (v w : V) :
    dot v w = dot u v * dot u w + dot (J u) v * dot (J u) w := by
  calc dot v w = dot (dot u v • u + dot (J u) v • J u) w := by rw [decomp hu]
       _ = _ := by simp

structure Tile where
  z : V
  u : V

def Tile.unit (a : Tile) : Prop := dot a.u a.u = 1
def Tile.point (a : Tile) (r s : ℝ) : V := a.z + r • a.u + s • J a.u
def Tile.closed (a : Tile) (p : V) : Prop :=
  ∃ r s : ℝ, |r| ≤ 1/2 ∧ |s| ≤ 1/2 ∧ a.point r s = p
def Tile.inner (a : Tile) (p : V) : Prop :=
  ∃ r s : ℝ, |r| < 1/2 ∧ |s| < 1/2 ∧ a.point r s = p
def Tile.fits (L : ℝ) (a : Tile) : Prop :=
  ∀ p : V, a.closed p → |p.1| ≤ L/2 ∧ |p.2| ≤ L/2
def Apart (a b : Tile) : Prop := ∀ p : V, a.inner p → b.inner p → False
def Packing {ι : Type} (L : ℝ) (A : ι → Tile) : Prop :=
  (∀ i, (A i).unit ∧ (A i).fits L) ∧ ∀ i j, i ≠ j → Apart (A i) (A j)
def Feasible (L : ℝ) : Prop := ∃ A : Fin 28 → Tile, Packing L A

def width (u n : V) : ℝ := (|dot n u| + |dot n (J u)|)/2

theorem inner_proj {a : Tile} (ha : a.unit) (p : V) :
    a.inner p ↔ |dot a.u (p-a.z)| < 1/2 ∧ |dot (J a.u) (p-a.z)| < 1/2 := by
  constructor
  · rintro ⟨r,s,hr,hs,rfl⟩
    unfold Tile.unit at ha
    simpa [Tile.point, ha] using And.intro hr hs
  · rintro ⟨h,k⟩
    refine ⟨_,_,h,k,?_⟩
    rw [Tile.point, add_assoc, decomp ha, add_sub_cancel]

theorem closed_proj {a : Tile} (ha : a.unit) (p : V) :
    a.closed p ↔ |dot a.u (p-a.z)| ≤ 1/2 ∧ |dot (J a.u) (p-a.z)| ≤ 1/2 := by
  constructor
  · rintro ⟨r,s,hr,hs,rfl⟩
    unfold Tile.unit at ha
    simpa [Tile.point, ha] using And.intro hr hs
  · rintro ⟨h,k⟩
    refine ⟨_,_,h,k,?_⟩
    rw [Tile.point, add_assoc, decomp ha, add_sub_cancel]

theorem width_pos {u n : V} (hu : dot u u = 1) (hn : n ≠ 0) : 0 < width u n := by
  have h : dot n u ≠ 0 ∨ dot n (J u) ≠ 0 := by
    by_contra! h
    have := decomp hu n
    rw [dot_comm u n, dot_comm (J u) n, h.1, h.2, zero_smul, zero_smul, add_zero] at this
    exact hn this.symm
  unfold width
  rcases h with h|h <;> positivity

theorem closed_support {a : Tile} {p : V} (hp : a.closed p) (n : V) :
    |dot n p - dot n a.z| ≤ width a.u n := by
  obtain ⟨r,s,hr,hs,rfl⟩ := hp
  have h := abs_add_le (r*dot n a.u) (s*dot n (J a.u))
  rw [abs_mul,abs_mul] at h
  rw [Tile.point, dot_add, dot_add, dot_smul, dot_smul,
    add_assoc, add_sub_cancel_left]
  unfold width
  linarith only [h,mul_le_mul_of_nonneg_right hr (abs_nonneg (dot n a.u)),
    mul_le_mul_of_nonneg_right hs (abs_nonneg (dot n (J a.u)))]

theorem inner_support {a : Tile} (ha : a.unit) {p : V} (hp : a.inner p) {n : V} (hn : n ≠ 0) :
    |dot n p - dot n a.z| < width a.u n := by
  obtain ⟨r,s,hr,hs,rfl⟩ := hp
  have h := abs_add_le (r*dot n a.u) (s*dot n (J a.u))
  rw [abs_mul,abs_mul] at h
  rw [Tile.point, dot_add, dot_add, dot_smul, dot_smul,
    add_assoc, add_sub_cancel_left]
  have h₁ := max_lt hr hs
  have h₂ := mul_lt_mul_of_pos_right h₁ (width_pos ha hn)
  have h₃ := mul_le_mul_of_nonneg_right (le_max_left |r| |s|) (abs_nonneg (dot n a.u))
  have h₄ := mul_le_mul_of_nonneg_right (le_max_right |r| |s|) (abs_nonneg (dot n (J a.u)))
  unfold width at h₂ ⊢
  linarith only [h,h₂,h₃,h₄]

theorem apart_of_axis {a b : Tile} (ha : a.unit) (hb : b.unit)
    {n : V} (hn : n ≠ 0) (h : width a.u n + width b.u n ≤ |dot n (a.z-b.z)|) :
    Apart a b := by
  intro p hp hq
  have a₁ := abs_lt.mp (inner_support ha hp hn)
  have b₁ := abs_lt.mp (inner_support hb hq hn)
  rw [dot_sub,le_abs] at h
  rcases h with h|h <;> linarith

theorem fits_of_axes {a : Tile} {L : ℝ} (hx : |a.z.1| + width a.u ex ≤ L/2)
    (hy : |a.z.2| + width a.u ey ≤ L/2) : a.fits L := by
  intro p hp
  have hx' := abs_le.mp (closed_support hp ex)
  have hy' := abs_le.mp (closed_support hp ey)
  simp only [ex_dot, ey_dot] at hx' hy'
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith [le_abs_self a.z.1, neg_le_abs a.z.1, le_abs_self a.z.2, neg_le_abs a.z.2]

end Sq28
