import Sq28.Prune

/-! Linking the mathematical grid to the finite table. -/
namespace Sq28.Discrete

structure Ready (g : Grid) : Prop where
  nonzero : g.q ≠ 0
  checked : inputOK (source g) = true

theorem base_ne {g : Grid} (hq : g.q ≠ 0) (a : ℕ) : (g.base a).d ≠ 0 := by
  intro he
  have hx : g.q*g.q-g.edge a*g.edge a = 0 := congrArg Prod.fst he
  have hy : 2*g.q*g.edge a = 0 := congrArg Prod.snd he
  have ha := (mul_eq_zero.mp hy).resolve_left (mul_ne_zero (by decide) hq)
  rw [ha, mul_zero, sub_zero] at hx
  exact mul_ne_zero hq hq hx

theorem turn_ne {u : Z2} (hu : u ≠ 0) : turn u ≠ 0 := by
  intro h
  exact hu (Prod.ext (congrArg Prod.snd h) (neg_eq_zero.mp (congrArg Prod.fst h)))

theorem ray_ne {g : Grid} (hq : g.q ≠ 0) (j : ℕ) : (g.ray j).d ≠ 0 := by
  have h := base_ne hq (j % g.K)
  simp only [Grid.ray,Ray.rotate,rot]
  split
  · exact h
  · exact turn_ne h
  · exact neg_ne_zero.mpr h
  · exact neg_ne_zero.mpr (turn_ne h)

theorem Ready.line {g : Grid} (hg : Ready g) {j : ℕ} (hj : j < 4*g.K) :
    lineOK (source g) j = true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp hg.checked).1 j (List.mem_range.mpr hj)

theorem Ready.basis {g : Grid} (hg : Ready g) (i : Label) {a : ℕ} (ha : a < g.K) :
    (basisFor (source g) i a).ok = true :=
  List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hg.checked).2 i
    (List.mem_finRange _)) a (List.mem_range.mpr ha)

theorem line_dir {g : Grid} (hg : Ready g) {j : ℕ} (hj : j < 4*g.K) :
    (lineFor (source g) j).d.z = (g.ray j).d := by
  have h := hg.line hj
  simp only [lineOK,Bool.and_eq_true,beq_iff_eq] at h
  exact h.1.1

theorem line_width {g : Grid} (hg : Ready g) {j a : ℕ} (hj : j < 4*g.K) (ha : a < g.K) :
    ((lineFor (source g) j).w a).toInt = g.width a j := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (hg.line hj)).2 a (List.mem_range.mpr ha)
  simp only [Line.w,lineFor,source,Array.getElem?_ofFn,dite_eq_left ha,Option.getD_some]
  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1

theorem line_inc {g : Grid} (j : ℕ) {a : ℕ} (ha : a < g.K) :
    (lineFor (source g) j).inc a = g.incident a j := by
  simp [Line.inc,lineFor,source,ha]

def Usable (l : Line) := LineOK l ∧ l.d.z ≠ 0

theorem line_usable {g : Grid} (hg : Ready g) {j : ℕ} (hj : j < 4*g.K) :
    Usable (lineFor (source g) j) := by
  refine ⟨⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hg.line hj)).1).2,?_⟩,?_⟩
  · intro a
    by_cases ha : a < g.K
    · have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (hg.line hj)).2 a (List.mem_range.mpr ha)
      simp only [Line.w,lineFor,source,Array.getElem?_ofFn,dite_eq_left ha,Option.getD_some]
      have k := (Bool.and_eq_true_iff.mp h).2
      simp only [within,decide_eq_true_eq,Int64.le_iff_toInt_le] at k
      exact k
    · simp only [Line.w,lineFor,source,Array.getElem?_ofFn,dite_eq_right ha,Option.getD_none]
      unfold Mag
      decide
  · rw [line_dir hg hj]
    exact ray_ne hg.nonzero j

theorem lines_usable {g : Grid} (hg : Ready g) :
    ∀ l ∈ linesFor (source g), Usable l := by
  intro l hl
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
  exact line_usable hg (List.mem_range.mp hj)

end Sq28.Discrete
