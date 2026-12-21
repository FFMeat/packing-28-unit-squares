import Sq28.Design
import Mathlib.Data.Fintype.Basic

/-! A kernel-checked packing at the algebraic endpoint. The tests below
use only integer linear forms. The proofs transfer their results to real
points of all 28 closed squares, independently of any external checker. -/
namespace Sq28
namespace Design

def wallTest (p : Design) : Bool :=
  Lin.absOK (Lin.length - p.wx) p.x && Lin.absOK (Lin.length - p.wx) p.y

def pairTest (p q : Design) : Bool :=
  Lin.far (p.wx+q.wx) (p.x-q.x) || Lin.far (p.wx+q.wx) (p.y-q.y) ||
  Lin.far (p.wa+q.wa) (p.a-q.a) || Lin.far (p.wa+q.wa) (p.b-q.b)

theorem wall_sound {p : Design} (h : p.wallTest = true) : p.tile.fits (side t) := by
  obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp h
  have x := Lin.abs_sound hx
  have y := Lin.abs_sound hy
  simp only [Lin.val_sub, Lin.val_length] at x y
  apply fits_of_axes
  · change |p.x.val/2| + _ ≤ _
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [x,p.widths.1]
  · change |p.y.val/2| + _ ≤ _
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [y,p.widths.2.1]

theorem apart_test {p q : Design} {n : V} (hn : n ≠ 0)
    {a b u v : Lin} (ha : a.val = 2*dot n p.tile.z) (hb : b.val = 2*dot n q.tile.z)
    (hu : u.val = 2*width p.tile.u n) (hv : v.val = 2*width q.tile.u n)
    (h : Lin.far (u+v) (a-b) = true) : Apart p.tile q.tile := by
  have f := Lin.far_sound h
  rw [Lin.val_add,Lin.val_sub,ha,hb,hu,hv,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at f
  apply apart_of_axis p.unit q.unit hn
  rw [dot_sub]
  linarith only [f]

theorem pair_sound {p q : Design} (hp : p.coherent) (hq : q.coherent)
    (h : p.pairTest q = true) : Apart p.tile q.tile := by
  have he : e ≠ 0 := by
    intro h
    have w := e_unit
    rw [h,zero_dot] at w
    norm_num at w
  have hj : J e ≠ 0 := by
    intro h
    apply he
    simpa using congrArg J h
  simp only [pairTest, Bool.or_eq_true] at h
  rcases h with ((hx|hy)|ha)|hb
  · refine apart_test (n:=ex) (by simp [ex]) ?_ ?_ p.widths.1 q.widths.1 hx
    all_goals rw [ex_dot]; simp [tile]; ring
  · refine apart_test (n:=ey) (by simp [ey]) ?_ ?_ p.widths.2.1 q.widths.2.1 hy
    all_goals rw [ey_dot]; simp [tile]; ring
  · exact apart_test he hp.1 hq.1 p.widths.2.2.1 q.widths.2.2.1 ha
  · exact apart_test hj hp.2 hq.2 p.widths.2.2.2 q.widths.2.2.2 hb

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem all_walls : ∀ i : Fin 28, (ref i).wallTest = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem all_pairs : ∀ i j : Fin 28, i < j → (ref i).pairTest (ref j) = true := by
  decide +kernel

end Design

theorem packing_reference : Packing (side t) reference := by
  constructor
  · intro i
    exact ⟨(Design.ref i).unit,Design.wall_sound (Design.all_walls i)⟩
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact Design.pair_sound (Design.ref_ok i) (Design.ref_ok j) (Design.all_pairs i j h)
    · intro p hp hq
      exact Design.pair_sound (Design.ref_ok j) (Design.ref_ok i) (Design.all_pairs j i h) p hq hp

theorem upper_bound : Feasible (side t) := ⟨reference,packing_reference⟩

end Sq28
