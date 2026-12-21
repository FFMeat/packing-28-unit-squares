import Sq28.Global.Direction
import Sq28.Global.Rack
import Sq28.Separation

/-! Move a real tile into an enclosing rational frame, then transfer the hit back. -/
noncomputable section
namespace Sq28.Global

def vec (p : Z2) : V := ((p.1 : ℝ), (p.2 : ℝ))
def center (a : Tile) : V := (4000000 : ℝ) • a.z
def board : ℝ := 582445 / 100000

theorem wall_box {a : Tile} {L : ℝ} (fit : a.fits L) (hf : first a.u)
    (hL : L ≤ board) :
    |(center a).1| + 2000000 * (a.u.1 + a.u.2) ≤ 11648900 ∧
    |(center a).2| + 2000000 * (a.u.1 + a.u.2) ≤ 11648900 := by
  have h := fits_iff.mp fit
  simp only [width, ex_dot, ey_dot, J, abs_neg, abs_of_nonneg hf.1, abs_of_nonneg hf.2] at h
  unfold board at hL
  simp only [center,Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul,
    abs_of_nonneg (show (0 : ℝ) ≤ 4000000 by norm_num)]
  constructor <;> linarith only [h.1,h.2,hL]

def mdir (c d e : ℤ) : V := ((c : ℝ) / e, (d : ℝ) / e)

theorem cde_norm (m : ℤ) : trigC m ^ 2 + trigD m ^ 2 = trigE m ^ 2 := by
  unfold trigC trigD trigE
  ring

theorem cde_dir (m : ℤ) :
    mdir (trigC m) (trigD m) (trigE m) = dir ((m : ℝ) / 4096) := by
  ext <;> simp only [mdir,trigC,trigD,trigE,dir] <;> push_cast <;> field_simp <;> ring

structure Sound (c d e w : ℤ) (q : Frame) : Prop where
  c_def : q.c = c
  d_def : q.d = d
  hc : 0 ≤ (c : ℝ)
  hd : 0 ≤ (d : ℝ)
  he : 0 < (e : ℝ)
  hr : 0 ≤ (q.r : ℝ)
  scale : (q.r : ℝ) * (2048+(w:ℝ)) ≤ 1998000 * (e:ℝ) * 2048
  extent : (q.h : ℝ)*((c:ℝ)+(d:ℝ)) < (e:ℝ)^2 * q.a
  wall : 9648900 * (e:ℝ)^2 ≤ q.h ∨
    (e:ℝ)*(2048*(11648900*(e:ℝ) - 2000000*((c:ℝ)+(d:ℝ))) +
      4000000*(w:ℝ)*(e:ℝ)) ≤ 2048*(q.h:ℝ)

theorem to_sound {c d e w : ℤ} {q : Frame} (h : certified c d e w q = true) :
    Sound c d e w q := by
  simp only [certified,decide_eq_true_eq] at h
  obtain ⟨a,b,hc,hd,he,hr,hs,hh,hw⟩ := h
  exact ⟨a,b,by exact_mod_cast hc,by exact_mod_cast hd,by exact_mod_cast he,
    by exact_mod_cast hr,by exact_mod_cast hs,by exact_mod_cast hh,by exact_mod_cast hw⟩

namespace Sound
variable {c d e w : ℤ} {q : Frame}

theorem wall_cap (h : Sound c d e w q) {u : V} {x : ℝ}
    (hu : dot u u = 1) (hf : first u) (hw : 0 ≤ (w:ℝ) / 2048)
    (close : dot (u - mdir c d e) (u - mdir c d e) ≤ ((w:ℝ) / 2048)^2)
    (hx : |x| + 2000000*(u.1+u.2) ≤ 11648900) :
    (e : ℝ)^2 * |x| ≤ q.h := by
  rcases h.wall with raw | row
  · have cut : |x| ≤ 9648900 := by linarith only [hx,sum_lower hu hf]
    exact (mul_le_mul_of_nonneg_left cut (sq_nonneg (e:ℝ))).trans (by rwa [mul_comm])
  · have bound := sum_close hw close
    simp only [mdir] at bound
    rw [← add_div] at bound
    have he := h.he
    have side : |x| ≤ 11648900 - 2000000*(((c:ℝ)+(d:ℝ))/e - 2*((w:ℝ)/2048)) :=
      by linarith only [hx,bound]
    have lim := mul_le_mul_of_nonneg_left side (sq_nonneg (e:ℝ))
    refine lim.trans ?_
    field_simp
    linarith only [row]

theorem enters (h : Sound c d e w q) (eq : c^2 + d^2 = e^2) (x y : ℝ)
    (hx : (e:ℝ)^2*|x| ≤ q.h) (hy : (e:ℝ)^2*|y| ≤ q.h) :
    q.Inside (c*x + d*y) (c*y - d*x) := by
  have he := h.he
  have en : (c:ℝ)^2 + (d:ℝ)^2 = (e:ℝ)^2 := by exact_mod_cast eq
  have north : (c:ℝ)*(c*x+d*y)-d*(c*y-d*x) = (e:ℝ)^2*x := by
    linear_combination x * en
  have east : (d:ℝ)*(c*x+d*y)+c*(c*y-d*x) = (e:ℝ)^2*y := by
    linear_combination y * en
  have box (u v : ℝ) (hu : (e:ℝ)^2*|u| ≤ q.h) (hv : (e:ℝ)^2*|v| ≤ q.h) :
      |(c:ℝ)*u| + |(d:ℝ)*v| < q.a := by
    rw [abs_mul,abs_mul,abs_of_nonneg h.hc,abs_of_nonneg h.hd]
    apply (mul_lt_mul_iff_right₀ (sq_pos_of_pos he)).mp
    linarith only [mul_le_mul_of_nonneg_left hu h.hc,mul_le_mul_of_nonneg_left hv h.hd,
      h.extent]
  constructor
  · rw [h.c_def,h.d_def,north,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact hx
  · rw [h.c_def,h.d_def,east,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact hy
  · exact (abs_add_le _ _).trans_lt (box x y hx hy)
  · exact (abs_sub _ _).trans_lt (box y x hy hx)
  · rw [h.c_def]; exact h.hc
  · rw [h.d_def]; exact h.hd

end Sound
end Sq28.Global
