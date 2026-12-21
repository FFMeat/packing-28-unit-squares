import Sq28.Euclidean

/-! The local estimates use the
sine of the relative rotation. The loss in cosine is quadratic. -/
noncomputable section
namespace Sq28

def displacement (p a : Tile) := a.z - p.z
def cosine (p a : Tile) := dot p.u a.u
def sine (p a : Tile) := dot (J p.u) a.u
def rotate (p a : Tile) (v : V) : V := cosine p a • v + sine p a • J v
def imagePt (p a : Tile) (x : V) : V := a.z + rotate p a (x-p.z)
def linPt (p a : Tile) (x n : V) :=
  dot n (displacement p a) + sine p a * dot n (J (x-p.z))

structure Close (h : ℝ) (p a : Tile) : Prop where
  nonneg : 0 ≤ h
  small : h ≤ 1/250
  original : p.unit
  actual : a.unit
  dx : |(displacement p a).1| ≤ h
  dy : |(displacement p a).2| ≤ h
  co : 0 ≤ cosine p a
  si : |sine p a| ≤ h

namespace Close
variable {p a : Tile} {h : ℝ}

theorem identity (H : Close h p a) : cosine p a ^ 2 + sine p a ^ 2 = 1 := by
  have f := dot_expand H.original a.u a.u
  have g := H.actual
  unfold Tile.unit at g
  unfold cosine sine
  rw [sq,sq,← f,g]

theorem loss (H : Close h p a) :
    0 ≤ 1 - cosine p a ∧ 1 - cosine p a ≤ 501/1000 * h^2 := by
  have hs := sq_le_sq_abs H.si
  have hl := H.nonneg
  have hu := H.small
  have hf := H.identity
  have hlo : 999/1000 ≤ cosine p a := by
    have hm := pow_le_pow_left₀ hl hu 2
    nlinarith [H.co]
  have hhi : 0 ≤ 1-cosine p a := by nlinarith [sq_nonneg (sine p a)]
  refine ⟨hhi,?_⟩
  nlinarith only [mul_le_mul_of_nonneg_right hlo hhi,hf,hs,sq_nonneg h]

theorem shift_short (H : Close h p a) : Short (displacement p a) (1415/1000 * h) :=
  Short.from_coordinates H.nonneg H.dx H.dy

theorem rot_unit (H : Close h p a) {n : V} (hn : dot n n = 1) :
    dot (rotate p a n) (rotate p a n) = 1 := by
  simp [rotate,hn]
  linarith only [H.identity]

theorem normal_shift (H : Close h p a) {n : V} (hn : dot n n = 1) :
    Short (rotate p a n - n) (1001/1000*h) := by
  refine ⟨mul_nonneg (by norm_num) H.nonneg,?_⟩
  rw [sub_dot,dot_sub,dot_sub,H.rot_unit hn,hn,dot_comm n (rotate p a n)]
  have H₁ : dot (rotate p a n) n = cosine p a := by simp [rotate,hn]
  rw [H₁]
  nlinarith only [H.loss.2, sq_nonneg h]

theorem restore (H : Close h p a) : rotate p a p.u = a.u := decomp H.original a.u

theorem rotate_J (p a : Tile) (v : V) : rotate p a (J v) = J (rotate p a v) := by
  simp [rotate]

theorem rotate_neg (p a : Tile) (v : V) : rotate p a (-v) = -rotate p a v := by
  ext <;> simp [rotate] <;> ring

theorem pull_axis (H : Close h p a) {n' : V} (hn : Axis a.u n') :
    ∃ n, Axis p.u n ∧ rotate p a n = n' := by
  rcases hn with hn|hn|hn|hn
  · exact ⟨p.u, Or.inl rfl, H.restore.trans hn.symm⟩
  · refine ⟨-p.u,Or.inr (Or.inl rfl),?_⟩
    rw [rotate_neg,H.restore,hn]
  · refine ⟨J p.u,Or.inr (Or.inr (Or.inl rfl)),?_⟩
    rw [rotate_J,H.restore,hn]
  · refine ⟨-J p.u,Or.inr (Or.inr (Or.inr rfl)),?_⟩
    rw [rotate_neg,rotate_J,H.restore,hn]

theorem material (H : Close h p a) {x : V} (hx : p.closed x) : a.closed (imagePt p a x) := by
  obtain ⟨i,j,hi,hj,rfl⟩ := hx
  refine ⟨i,j,hi,hj,?_⟩
  have he (v w : V) : rotate p a (i • v + j • w) =
      i • rotate p a v + j • rotate p a w := by
    ext <;> simp [rotate] <;> ring
  unfold imagePt
  unfold Tile.point
  rw [add_assoc,add_assoc p.z,add_sub_cancel_left,he,rotate_J,H.restore]

theorem same_of_zero (H : Close 0 p a) : a = p := by
  have x := abs_nonpos_iff.mp H.dx
  have y := abs_nonpos_iff.mp H.dy
  have hs := abs_nonpos_iff.mp H.si
  have hc : cosine p a = 1 := by linarith [H.loss.1,H.loss.2]
  have hu := H.restore
  simp [rotate,hc,hs] at hu
  have hz : a.z = p.z := by
    apply sub_eq_zero.mp
    exact Prod.ext x y
  cases a
  cases p
  simp_all

end Close
end Sq28
