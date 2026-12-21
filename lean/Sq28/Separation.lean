import Sq28.Plane
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.FieldSimp

/-! Existence of a separating linear functional for disjoint interiors.
Approach the extreme points from the open box to include boundary contacts. -/
noncomputable section
namespace Sq28

def Separates (a b : Tile) (n : V) : Prop :=
  width a.u n + width b.u n ≤ dot n (b.z - a.z)

def Axis (u n : V) : Prop := n = u ∨ n = -u ∨ n = J u ∨ n = -J u

theorem Axis.norm {u n : V} (h : Axis u n) (hu : dot u u = 1) : dot n n = 1 := by
  rcases h with h|h|h|h <;> rw [h] <;> simp [hu]

theorem Axis.ne {u n : V} (h : Axis u n) (hu : dot u u = 1) : n ≠ 0 := by
  have := h.norm hu
  rintro rfl
  simp at this

theorem width_neg (u n : V) : width u (-n) = width u n := by simp [width]
theorem width_J (u n : V) : width u (J n) = width u n := by
  rw [width,width,dot_JJ,dot_J,abs_neg,add_comm]

theorem width_smul (u n : V) (k : ℝ) : width u (k • n) = |k| * width u n := by
  simp [width,abs_mul]
  ring

theorem Separates.pos_smul {a b : Tile} {n : V} (h : Separates a b n)
    {k : ℝ} (hk : 0 < k) : Separates a b (k • n) := by
  unfold Separates at h ⊢
  rw [width_smul,width_smul,abs_of_pos hk,smul_dot,← mul_add]
  exact mul_le_mul_of_nonneg_left h hk.le

theorem Separates.material {a b : Tile} {n p q : V} (h : Separates a b n)
    (hp : a.closed p) (hq : b.closed q) : 0 ≤ dot n (q-p) := by
  unfold Separates at h
  rw [dot_sub] at h ⊢
  linarith [(abs_le.mp (closed_support hp n)).2, (abs_le.mp (closed_support hq n)).1]

private theorem mix_half {x y α β : ℝ} (hx : |x| < 1/2) (hy : |y| < 1/2)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : α + β = 1) : |α*x+β*y| < 1/2 := by
  let m := max |x| |y|
  have hm : m < 1/2 := max_lt hx hy
  calc
    |α*x+β*y| ≤ |α*x|+|β*y| := abs_add_le _ _
    _ = α*|x|+β*|y| := by rw [abs_mul,abs_mul,abs_of_nonneg hα,abs_of_nonneg hβ]
    _ ≤ α*m+β*m := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hα)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hβ)
    _ = m := by rw [← add_mul,h,one_mul]
    _ < 1/2 := hm

theorem inner_convex (a : Tile) : Convex ℝ {p | a.inner p} := by
  rintro x ⟨i,j,hi,hj,rfl⟩ y ⟨r,s,hr,hs,rfl⟩ α β hα hβ h
  refine ⟨α*i+β*r,α*j+β*s,mix_half hi hr hα hβ h,mix_half hj hs hα hβ h,?_⟩
  ext
  · simp [Tile.point]; linear_combination -a.z.1 * h
  · simp [Tile.point]; linear_combination -a.z.2 * h

theorem inner_open {a : Tile} (ha : a.unit) : IsOpen {p | a.inner p} := by
  simp_rw [inner_proj ha]
  change IsOpen ({p : V | |dot a.u (p - a.z)| < 1/2} ∩
    {p : V | |dot (J a.u) (p - a.z)| < 1/2})
  unfold dot
  apply IsOpen.inter <;> apply isOpen_lt <;> fun_prop

theorem center_inner (a : Tile) : a.inner a.z := by
  refine ⟨0,0,by norm_num,by norm_num,?_⟩
  simp [Tile.point]

def signCoord (k x : ℝ) : ℝ := if x < 0 then -k/2 else k/2

theorem signCoord_abs (x : ℝ) {k : ℝ} (h : 0 ≤ k) : |signCoord k x| = k/2 := by
  unfold signCoord
  split <;> simp [neg_div,abs_of_nonneg (show 0 ≤ k/2 by linarith)]

theorem signCoord_mul (k x : ℝ) : signCoord k x * x = k * |x| / 2 := by
  unfold signCoord
  split
  next h => rw [abs_of_neg h]; ring
  next h => rw [abs_of_nonneg (le_of_not_gt h)]; ring

def Tile.tip (a : Tile) (n : V) (k : ℝ) :=
  a.point (signCoord k (dot n a.u)) (signCoord k (dot n (J a.u)))

theorem Tile.tip_dot (a : Tile) (n : V) (k : ℝ) :
    dot n (a.tip n k) = dot n a.z + k * width a.u n := by
  simp only [Tile.tip,Tile.point,dot_add,dot_smul,signCoord_mul,width]
  ring

theorem Tile.tip_inner (a : Tile) (n : V) {k : ℝ} (h : 0 ≤ k) (h' : k < 1) :
    a.inner (a.tip n k) := by
  refine ⟨_,_,?_,?_,rfl⟩ <;> rw [signCoord_abs _ h] <;> linarith

theorem Tile.tip_closed (a : Tile) (n : V) : a.closed (a.tip n 1) := by
  refine ⟨_,_,?_,?_,rfl⟩ <;> rw [signCoord_abs _ (by norm_num : (0:ℝ) ≤ 1)]

theorem fits_iff {a : Tile} {L : ℝ} : a.fits L ↔
    |a.z.1| + width a.u ex ≤ L/2 ∧ |a.z.2| + width a.u ey ≤ L/2 := by
  refine ⟨fun h => ?_,fun h => fits_of_axes h.1 h.2⟩
  have half (n : V) (hd : ∀ p, a.closed p → |dot n p| ≤ L/2) :
      |dot n a.z|+width a.u n ≤ L/2 := by
    have h₁ := (abs_le.mp (hd _ (a.tip_closed n))).2
    rw [a.tip_dot,one_mul] at h₁
    have h₂ := (abs_le.mp (hd _ (a.tip_closed (-n)))).1
    have h₃ := a.tip_dot (-n) 1
    rw [neg_dot,neg_dot,width_neg,one_mul] at h₃
    rcases le_total 0 (dot n a.z) with hn|hn
    · rw [abs_of_nonneg hn]; exact h₁
    · rw [abs_of_nonpos hn]; linarith
  constructor
  · simpa only [ex_dot] using half ex (fun p hp => by rw [ex_dot]; exact (h p hp).1)
  · simpa only [ey_dot] using half ey (fun p hp => by rw [ey_dot]; exact (h p hp).2)

theorem exists_separation {a b : Tile} (ha : a.unit) (hb : b.unit) (h : Apart a b) :
    ∃ n : V, n ≠ 0 ∧ Separates a b n := by
  obtain ⟨f,r,hs,ht⟩ := geometric_hahn_banach_open (inner_convex a) (inner_open ha)
    (inner_convex b) (Set.disjoint_left.mpr (fun {p} hp hq => h p hp hq))
  let n : V := (f ex,f ey)
  have of_f (v : V) : f v = dot n v := by
    have hz : v = v.1 • ex + v.2 • ey := by ext <;> simp [ex,ey]
    calc f v = f (v.1 • ex + v.2 • ey) := congrArg f hz
         _ = dot n v := by rw [map_add,map_smul,map_smul]; simp [n,dot]; ring
  have ht' (p q : V) (hp : a.inner p) (hq : b.inner q) : dot n p < dot n q := by
    rw [← of_f,← of_f]
    exact lt_of_lt_of_le (hs p hp) (ht q hq)
  have hcent := ht' _ _ (center_inner a) (center_inner b)
  have hn : n ≠ 0 := by
    intro hzero
    simp [hzero] at hcent
  refine ⟨n,hn,?_⟩
  let w := width a.u n + width b.u n
  let d := dot n (b.z-a.z)
  have hw : 0 < w := add_pos (width_pos ha hn) (width_pos hb hn)
  have hd : 0 < d := by unfold d; rw [dot_sub]; linarith
  change w ≤ d
  by_contra! bad
  let k := (d+w)/(2*w)
  have hk : 0 ≤ k := by unfold k; positivity
  have hk' : k < 1 := by unfold k; rw [div_lt_iff₀ (by positivity)]; linarith
  have eq : 2*w*k = d+w := by unfold k; field_simp
  have hs' := ht' _ _ (a.tip_inner n hk hk') (b.tip_inner (-n) hk hk')
  rw [a.tip_dot] at hs'
  have hb' := b.tip_dot (-n) k
  rw [neg_dot,neg_dot,width_neg] at hb'
  unfold d w at bad eq
  rw [dot_sub] at bad eq
  linarith only [eq,hs',hb',bad]

end Sq28
