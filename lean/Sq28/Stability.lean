import Sq28.Certification
import Sq28.Global.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Quantitative stability at and just above the minimum. The center
coordinates and the actual relative angle are bounded in ordinary units. -/
noncomputable section
namespace Sq28
open Combination

theorem close_inequality {F : TileId → Tile} {L h : ℝ} (hf : Packing L F)
    (hL : side t ≤ L) (hc : ∀ k, Close h (reference k) (F k)) {i : TileId}
    {j : Component} (he : |readCoord (reference i) (F i) j| = h) :
    h ≤ h/10000 + 232*h^2 + 9968/1000*(L-side t) := by
  obtain ⟨u,hu⟩ := checked_signed i j true
  obtain ⟨v,hv⟩ := checked_signed i j false
  have a := signed_bound hf hL hc hu
  have b := signed_bound hf hL hc hv
  simp only [ite_true,Bool.false_eq_true,ite_false] at a b
  exact he.ge.trans (abs_le.mpr ⟨by linarith only [a],b⟩)

theorem shrink_error {h ε : ℝ} (hp : 0 ≤ h) (hs : h ≤ 1/250)
    (he : ε ≤ 54/10^7) (ineq : h ≤ h/10000 + 232*h^2 + 9968/1000*ε) :
    h ≤ 10098/1000 * ε := by
  have aux {u : ℝ} (hu : h ≤ u) : (1-1/10000-232*u)*h ≤ 9968/1000*ε := by
    linarith only [ineq,mul_le_mul_of_nonneg_right hu hp]
  have a : h ≤ 760/10^6 := by linarith only [aux hs,he]
  have b : h ≤ 66/10^6 := by linarith only [aux a,he]
  have c : h ≤ 55/10^6 := by linarith only [aux b,he]
  linarith only [aux c,hp]

theorem matched_error {F : TileId → Tile} {L : ℝ} (hf : Packing L F)
    (hm : Matched F) (hL : side t ≤ L) (hB : L ≤ Global.board) :
    ∃ h, (∀ k, Close h (reference k) (F k)) ∧ h ≤ 10098/1000 * (L-side t) := by
  obtain ⟨h,i,j,hc,eq⟩ := max_error hf hm
  have small : L - side t ≤ 54/10^7 := by
    unfold Global.board at hB
    linarith only [hB,side_bounds.1]
  exact ⟨h,hc, shrink_error (hc i).nonneg (hc i).small small (close_inequality hf hL hc eq)⟩

def turnError (p a : Tile) := Real.arcsin (sine p a)

theorem Close.turn_eq {p a : Tile} {h : ℝ} (H : Close h p a) :
    Real.cos (turnError p a) = cosine p a ∧ Real.sin (turnError p a) = sine p a := by
  obtain ⟨hl,hr⟩ := abs_le.mp H.si
  unfold turnError
  constructor
  · rw [Real.cos_arcsin,show 1 - sine p a ^ 2 = cosine p a ^ 2 by linarith only [H.identity],
      Real.sqrt_sq_eq_abs, abs_of_nonneg H.co]
  · exact Real.sin_arcsin (by linarith only [H.small,hl]) (by linarith only [H.small,hr])

theorem Close.turn_bound {p a : Tile} {h : ℝ} (H : Close h p a) :
    |turnError p a| ≤ 10001/10000*h := by
  have c₀ : 99999/100000 ≤ cosine p a := by
    have hsq := pow_le_pow_left₀ H.nonneg H.small 2
    linarith only [H.loss.2,hsq]
  have h₁ : Real.arcsin |sine p a| = |turnError p a| := by
    unfold turnError
    rcases le_total 0 (sine p a) with hp|hp
    · rw [abs_of_nonneg hp,abs_of_nonneg (Real.arcsin_nonneg.mpr hp)]
    · rw [abs_of_nonpos hp,Real.arcsin_neg,abs_of_nonpos (Real.arcsin_nonpos.mpr hp)]
  have h₂ : |turnError p a| < Real.pi/2 := by
    rw [← h₁,Real.arcsin_lt_pi_div_two]
    exact H.si.trans_lt (by linarith only [H.small])
  have h₃ := Real.le_tan (abs_nonneg _) h₂
  rw [Real.tan_eq_sin_div_cos,Real.cos_abs,H.turn_eq.1,
    le_div_iff₀ (show 0 < cosine p a by linarith only [c₀])] at h₃
  have h₄ : Real.sin |turnError p a| = |sine p a| := by
    rw [← h₁,Real.sin_arcsin]
    · linarith [abs_nonneg (sine p a)]
    · exact H.si.trans (by linarith only [H.small])
  linarith only [h₃,h₄,H.si,mul_le_mul_of_nonneg_left c₀ (abs_nonneg (turnError p a)),H.nonneg]

def Stable (L : ℝ) (F : TileId → Tile) : Prop :=
  ∀ i, let p := reference i
       let a := F i
       let r := 101/10 * (L-side t)
       |a.z.1 - p.z.1| ≤ r ∧ |a.z.2 - p.z.2| ≤ r ∧
         0 ≤ cosine p a ∧ |turnError p a| ≤ r

theorem matched_stable {L : ℝ} {F : TileId → Tile} (hf : Packing L F)
    (hm : Matched F) (hL : side t ≤ L) (hB : L ≤ Global.board) : Stable L F := by
  obtain ⟨h,hc,hen⟩ := matched_error hf hm hL hB
  intro i
  have hd : h ≤ 101/10 * (L-side t) := by linarith only [hL,hen]
  refine ⟨(hc i).dx.trans hd,(hc i).dy.trans hd,(hc i).co,?_⟩
  linarith only [(hc i).turn_bound,hen,hL]

theorem stability_of_checks (results : Discrete.Checks)
    {L : ℝ} (hB : L ≤ Global.board) {f : TileId → Tile} (hf : Packing L f) :
    ∃ g, Global.Corresponds f g ∧ Packing L g ∧ Stable L g := by
  have hL := (least_of_global (Global.global_of_results results.results results.refinement)).2
    (show Feasible L from ⟨_,hf⟩)
  obtain ⟨g,hg,hm,hcorr⟩ := Global.match_packing results.results results.refinement hB hf
  exact ⟨g,hcorr,hg,matched_stable hg hm hL hB⟩

end Sq28
