import Sq28.Tilt

/-! Count the two tilt ranges on the original indices. -/
noncomputable section
namespace Sq28
open Real

def baseAngle (i : TileId) : ℝ := if (Design.ref i).tilted then designAngle else 0

theorem base_axis (i : TileId) : (reference i).u = Original.axis (baseAngle i) := by
  change (if (Design.ref i).tilted then e else ex) = _
  cases b : (Design.ref i).tilted <;>
    simp [baseAngle,b,Original.axis,designAngle_eq,ex,e]

theorem recover_angle {i : TileId} {a : Tile} {h : ℝ} (hc : Close h (reference i) a) :
    a.u = Original.axis (baseAngle i + turnError (reference i) a) := by
  calc
    a.u = rotate (reference i) a (reference i).u := hc.restore.symm
    _ = _ := by
      rw [rotate,← hc.turn_eq.1,← hc.turn_eq.2,base_axis]
      ext <;> simp [Original.axis,J,cos_add,sin_add] <;> ring

theorem degree_turn {x L : ℝ} (hB : L ≤ Global.board) (hx : |x| ≤ 101/10*(L-side t)) :
    |degrees x| < 32/10000 := by
  unfold Global.board at hB
  rw [degrees,abs_div,abs_mul,abs_of_pos pi_pos,abs_of_pos (by norm_num : (0:ℝ) < 180),
    div_lt_iff₀ pi_pos]
  linarith only [hx,hB,side_bounds.1,pi_gt_d4]

theorem quarter_of_degrees {x : ℝ} (hx : |degrees x| ≤ 45) : |x| ≤ π/4 := by
  rw [degrees,abs_div,abs_mul,abs_of_pos pi_pos,abs_of_pos (by norm_num : (0:ℝ) < 180),
    div_le_iff₀ pi_pos] at hx
  linarith only [hx]

theorem degrees_abs (x : ℝ) : degrees |x| = |degrees x| := by
  rw [degrees,degrees,abs_div,abs_mul,abs_of_pos pi_pos,abs_of_pos (by norm_num : (0:ℝ) < 180)]

theorem degrees_add (x y : ℝ) : degrees (x+y) = degrees x + degrees y := by
  unfold degrees
  ring

def tiltSet : Finset TileId := Finset.univ.filter fun i => (Design.ref i).tilted

theorem tilt_count : tiltSet.card = 12 := by decide +kernel

def TwoRanges (S : Finset TileId) (a : TileId → ℝ) : Prop :=
  S.card = 12 ∧ Sᶜ.card = 16 ∧
  (∀ i ∈ S, 30288/1000 < a i ∧ a i < 30295/1000) ∧
  ∀ i ∉ S, a i < 32/10000

theorem design_ranges (b : TileId → ℝ) (hb : ∀ i, |degrees (b i)| < 32/10000) :
    TwoRanges tiltSet (fun i => degrees (tilt (baseAngle i + b i))) := by
  refine ⟨tilt_count,?_,?_,?_⟩
  · rw [Finset.card_compl,tilt_count]
    rfl
  · intro i hi
    have flag := (Finset.mem_filter.mp hi).2
    simp only [baseAngle,ite_eq_left flag]
    have a : 30288/1000 < degrees (designAngle + b i) ∧
        degrees (designAngle + b i) < 30295/1000 := by
      rw [degrees_add]
      obtain ⟨l,u⟩ := design_angle_bounds
      obtain ⟨v,w⟩ := abs_lt.mp (hb i)
      constructor <;> linarith
    have pos : 0 < degrees (designAngle + b i) := by linarith [a.1]
    have quarter : |degrees (designAngle + b i)| ≤ 45 := by
      rw [abs_of_pos pos]
      linarith [a.2]
    rw [tilt_quarter (quarter_of_degrees quarter),degrees_abs,abs_of_pos pos]
    exact a
  · intro i hi
    have flag : ¬ (Design.ref i).tilted = true :=
      fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩)
    simp only [baseAngle,ite_eq_right flag,zero_add]
    rw [tilt_quarter (quarter_of_degrees ((hb i).le.trans (by norm_num))),degrees_abs]
    exact hb i

theorem reindex_ranges {f g : TileId → ℝ} {S : Finset TileId} (h : TwoRanges S g)
    (σ : TileId ≃ TileId) (eq : ∀ i, f (σ i) = g i) :
    TwoRanges (S.map σ.toEmbedding) f := by
  refine ⟨by rw [Finset.card_map,h.1],?_,?_,?_⟩
  · rw [Finset.card_compl,Finset.card_map,← Finset.card_compl]
    exact h.2.1
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    change 30288/1000 < f (σ i) ∧ f (σ i) < 30295/1000
    rw [eq]
    exact h.2.2.1 i hi
  · intro j hj
    obtain ⟨i,rfl⟩ := σ.surjective j
    rw [eq]
    exact h.2.2.2 i (fun hi => hj (Finset.mem_map.mpr ⟨i,hi,rfl⟩))

theorem ranges_of_checks (results : Discrete.Checks)
    {L : ℝ} (hB : L ≤ Global.board) {f : TileId → Tile} (hf : Packing L f) :
    ∃ S, TwoRanges S (fun i => degrees (inclination (f i).u)) := by
  have hL := (least_of_global (Global.global_of_results results.results results.refinement)).2
    (show Feasible L from ⟨_,hf⟩)
  obtain ⟨g,hg,hm,k,σ,eq⟩ := Global.match_packing results.results results.refinement hB hf
  have st := matched_stable hg hm hL hB
  let b := fun i => turnError (reference i) (g i)
  have hb : ∀ i, |degrees (b i)| < 32/10000 := fun i => degree_turn hB (st i).2.2.2
  refine ⟨_,reindex_ranges (design_ranges b hb) σ ?_⟩
  intro i
  obtain ⟨x,y,c₀,s₀⟩ := hm i
  have hc : Close (1/250) (reference i) (g i) :=
    ⟨by norm_num,le_rfl,(packing_reference.1 i).1,(hg.1 i).1,x,y,c₀,s₀⟩
  rw [← inclination_mirror k (f (σ i)).u, ← inclination_axis (eq i).2, recover_angle hc]
  rfl

theorem exact_tilts {f : TileId → Tile} (hp : Global.SamePacking f) :
    ∃ S : Finset TileId, S.card = 12 ∧ Sᶜ.card = 16 ∧
      ∀ i, inclination (f i).u = if i ∈ S then designAngle else 0 := by
  obtain ⟨k,σ,eq⟩ := hp
  have ha : tilt designAngle = designAngle := by
    have pos := Real.arcsin_nonneg.mpr s_pos.le
    have H : |degrees designAngle| ≤ 45 := by
      obtain ⟨a,b⟩ := design_angle_bounds
      rw [abs_le]
      constructor <;> linarith
    exact (tilt_quarter (quarter_of_degrees H)).trans (abs_of_nonneg pos)
  have hz : tilt 0 = 0 := by simp [tilt,Original.axis,inclination]
  refine ⟨tiltSet.map σ.toEmbedding,by rw [Finset.card_map,tilt_count],?_,?_⟩
  · rw [Finset.card_compl,Finset.card_map,tilt_count]
    rfl
  · intro j
    obtain ⟨i,rfl⟩ := σ.surjective j
    rw [← inclination_mirror k (f (σ i)).u,← inclination_axis (eq i).2,base_axis]
    simp only [Finset.mem_map_equiv,Equiv.symm_apply_apply]
    change tilt (baseAngle i) = _
    cases h : (Design.ref i).tilted <;> simp [baseAngle,h,tiltSet,ha,hz]

end Sq28
