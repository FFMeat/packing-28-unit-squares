import Sq28.Global.Targets

/-! The refinement test gives either a small turn relative to the exact
tilted frame or a small turn from a coordinate axis. The last upright bin
uses the other axis of the candidate tile. -/
noncomputable section
namespace Sq28.Global
open Sq28.Discrete (Grid)

def Aligned (u v : V) : Prop := 0 ≤ dot u v ∧ |dot (J u) v| ≤ 1/250

theorem small_turn {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (h : |2*(x-t)| ≤ 1/250) : Aligned e (dir x) := by
  have hu : dot (J e) (J e) = 1 := by rw [dot_JJ,e_unit]
  have hp := proj_bound hu (by norm_num) (chord_bound h)
  change |dot (J e) (dir x-e)| ≤ 1/250 at hp
  rw [dot_sub,dot_J_left,sub_zero] at hp
  exact ⟨first_dot ⟨c_pos.le,s_pos.le⟩ (dir_first hx hx'),hp⟩

theorem upright_turn {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (h : 500*x ≤ 1 ∨ 500*(1-x) ≤ 1+x) :
    ∃ v, Axis (dir x) v ∧ Aligned ex v := by
  have hf := dir_first hx hx'
  have e : J ex = ey := by ext <;> norm_num [J,ex,ey]
  rcases h with lo|hi
  · refine ⟨dir x,.inl rfl,?_,?_⟩
    · rw [ex_dot]; exact hf.1
    rw [e,ey_dot,abs_of_nonneg hf.2]
    change 2*x / (1+x^2) ≤ 1/250
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith only [lo,sq_nonneg x])
  · refine ⟨-J (dir x),.inr (.inr (.inr rfl)),?_,?_⟩
    · rw [dot_neg,ex_dot]
      simpa only [J,neg_neg] using hf.2
    rw [dot_neg,dot_JJ,abs_neg,ex_dot,abs_of_nonneg hf.1]
    change (1-x^2) / (1+x^2) ≤ 1/250
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hi (show 0 ≤ 1+x by positivity),sq_nonneg (1-x)]

namespace Good
variable {g : Grid} (G : Good g)
include G

theorem tilted_axis {a : ℕ} {u : V} (h : InCell g a u)
    (ht : g.angleOK false a = true) : Aligned e u := by
  obtain ⟨x,l,r,rfl⟩ := h.param
  have cond : g.q*(270677-2000) ≤ 1000000*g.edge a ∧
      1000000*g.edge (a+1) ≤ g.q*(270676+2000) := of_decide_eq_true ht
  have lo := (Int.cast_le (R:=ℝ)).mpr cond.1
  have hi := (Int.cast_le (R:=ℝ)).mpr cond.2
  push_cast at lo hi
  have low : 268677/1000000 ≤ angle g a := by
    apply (le_div_iff₀ G.qpos).mpr
    linarith only [lo]
  have high : angle g (a+1) ≤ 272676/1000000 := by
    apply (div_le_iff₀ G.qpos).mpr
    linarith only [hi]
  have tl := t_bounds.1
  have th := t_bounds.2
  unfold lower at tl
  unfold upper at th
  apply small_turn ((G.bounds h.bin.le).1.trans l) (r.trans (G.bounds h.bin).2)
  rw [abs_le]
  constructor <;> linarith only [tl,th,low,high,l,r]

theorem upright_axis {a : ℕ} {u : V} (h : InCell g a u)
    (ht : g.angleOK true a = true) : ∃ v, Axis u v ∧ Aligned ex v := by
  obtain ⟨x,l,r,rfl⟩ := h.param
  have cond : 500*g.edge (a+1) ≤ g.q ∨
      500*(g.q-g.edge a) ≤ g.q+g.edge a := of_decide_eq_true ht
  apply upright_turn ((G.bounds h.bin.le).1.trans l) (r.trans (G.bounds h.bin).2)
  rcases cond with lo|hi
  · have bd := (Int.cast_le (R:=ℝ)).mpr lo
    push_cast at bd
    have low : angle g (a+1) ≤ 1/500 := by
      apply (div_le_iff₀ G.qpos).mpr
      linarith only [bd]
    exact .inl (by linarith only [r,low])
  · have bd := (Int.cast_le (R:=ℝ)).mpr hi
    push_cast at bd
    have high : 499/501 ≤ angle g a := by
      apply (le_div_iff₀ G.qpos).mpr
      linarith only [bd]
    exact .inr (by linarith only [l,high])

end Good
end Sq28.Global
