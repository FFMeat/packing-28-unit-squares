import Sq28.Global.Blend
import Sq28.DiscreteData

/-! All grids share one proof that the closed bins cover the first quadrant.
No uniqueness is needed at a boundary. -/
namespace Sq28.Global
open Sq28.Discrete (Grid mainGrids bridge)

def checkGrid (g : Grid) : Bool :=
  decide (0 < g.q ∧ 0 < g.K ∧ g.edge 0 = 0 ∧ g.edge g.K = g.q) &&
    (List.range g.K).all fun i => decide (g.edge i < g.edge (i+1))

structure Good (g : Grid) : Prop where
  q : 0 < g.q
  K : 0 < g.K
  start : g.edge 0 = 0
  last : g.edge g.K = g.q
  step : ∀ i, i < g.K → g.edge i < g.edge (i+1)

theorem good_of_checked {g : Grid} (h : checkGrid g = true) : Good g := by
  obtain ⟨v,w⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hq,hK,h0,h1⟩ := of_decide_eq_true v
  exact ⟨hq,hK,h0,h1,fun i hi => of_decide_eq_true
    (List.all_eq_true.mp w i (List.mem_range.mpr hi))⟩

set_option maxRecDepth 4000
set_option maxHeartbeats 2500000
private theorem valid_bridge : checkGrid Discrete.bridge = true := by decide +kernel
private theorem valid_coarse : checkGrid Discrete.coarse = true := by decide +kernel
private theorem valid_focus : checkGrid Discrete.focus = true := by decide +kernel
private theorem valid_medium : checkGrid Discrete.medium = true := by decide +kernel
private theorem valid_fine : checkGrid Discrete.fine = true := by decide +kernel
private theorem valid_mixed : checkGrid Discrete.mixed = true := by decide +kernel
private theorem valid_extra : checkGrid Discrete.extra = true := by decide +kernel

theorem good_grids : (bridge :: mainGrids).all checkGrid = true := by
  simp only [mainGrids,List.all_cons,List.all_nil,valid_bridge,valid_coarse,valid_focus,valid_medium,valid_fine,valid_mixed,valid_extra,
    Bool.and_self]

theorem main_good {g : Grid} (hg : g ∈ mainGrids) : Good g :=
  good_of_checked (List.all_eq_true.mp good_grids _ (List.mem_cons_of_mem _ hg))

theorem bridge_good : Good bridge :=
  good_of_checked (List.all_eq_true.mp good_grids _ (List.mem_cons_self ..))

noncomputable section
def angle (g : Grid) (a : ℕ) : ℝ := (g.edge a : ℝ) / g.q
def boundary (g : Grid) (a : ℕ) := dir (angle g a)
def gamma (g : Grid) (a : ℕ) := discount (angle g a) (angle g (a+1))

structure InCell (g : Grid) (a : ℕ) (u : V) : Prop where
  bin : a < g.K
  param : ∃ x, angle g a ≤ x ∧ x ≤ angle g (a+1) ∧ u = dir x

private theorem closed_cover (t : ℕ → ℝ) (x : ℝ) (n : ℕ) (h : 0 < n)
    (lo : t 0 ≤ x) (hi : x ≤ t n) : ∃ a < n, t a ≤ x ∧ x ≤ t (a+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases le_or_gt (t n) x with left|right
    · exact ⟨n,by omega,left,hi⟩
    have hn : 0 < n := by
      by_contra! h0
      have eq : n = 0 := by omega
      rw [eq] at right
      exact not_lt_of_ge lo right
    obtain ⟨a,ha,hx⟩ := ih hn right.le
    exact ⟨a,by omega,hx⟩

namespace Good
variable {g : Grid} (G : Good g)
include G

theorem qpos : 0 < (g.q : ℝ) := by exact_mod_cast G.q
theorem angle_zero : angle g 0 = 0 := by simp [angle,G.start]
theorem angle_one : angle g g.K = 1 := by simp [angle,G.last,ne_of_gt G.qpos]

theorem strict {j : ℕ} (h : j < g.K) : angle g j < angle g (j+1) := by
  apply (div_lt_div_iff_of_pos_right G.qpos).mpr
  exact_mod_cast G.step j h

theorem mono {j k : ℕ} (h : j ≤ k) (hk : k ≤ g.K) : angle g j ≤ angle g k := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k h ih => exact (ih (by omega)).trans (G.strict (by omega : k < g.K)).le

theorem bounds {j : ℕ} (h : j ≤ g.K) : 0 ≤ angle g j ∧ angle g j ≤ 1 := by
  exact ⟨G.angle_zero ▸ G.mono (Nat.zero_le j) h, G.angle_one ▸ G.mono h le_rfl⟩

theorem cover_bin {u : V} (hu : dot u u = 1) (hf : first u) : ∃ a, InCell g a u := by
  obtain ⟨x,hx,hx',h⟩ := first_param hu hf
  obtain ⟨a,ha,hl,hr⟩ := closed_cover (angle g) x g.K G.K
    (by rwa [G.angle_zero]) (by rwa [G.angle_one])
  exact ⟨a,ha,x,hl,hr,h⟩

theorem blend {u : V} {a : ℕ} (h : InCell g a u) :
    Nonempty (Blend u (boundary g a) (boundary g (a+1)) (gamma g a)) := by
  obtain ⟨x,l,r,e⟩ := h.param
  rw [e]
  exact interpolate (G.bounds h.bin.le).1 l r (G.strict h.bin)

end Good
end
end Sq28.Global
