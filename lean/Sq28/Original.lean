import Sq28.Plane
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Tactic.FunProp

/-! The original problem in corner coordinates on [0,L]². Angles are
arbitrary reals, and the disjointness condition uses topological interior. -/
noncomputable section
namespace Sq28.Original

open Set

/-- Rotate a point by θ and then translate by the corner o. -/
def place (o : V) (θ : ℝ) (x : V) : V :=
  (o.1 + x.1 * Real.cos θ - x.2 * Real.sin θ,
   o.2 + x.1 * Real.sin θ + x.2 * Real.cos θ)

def square (o : V) (θ : ℝ) : Set V :=
  place o θ '' (Icc 0 1 ×ˢ Icc 0 1)

def board (L : ℝ) : Set V := Icc 0 L ×ˢ Icc 0 L

def Admissible (L : ℝ) : Prop :=
  ∃ (o : Fin 28 → V) (θ : Fin 28 → ℝ),
    (∀ i, square (o i) (θ i) ⊆ board L) ∧
    ∀ i j, i ≠ j → Disjoint (interior (square (o i) (θ i)))
      (interior (square (o j) (θ j)))

def undo (o : V) (θ : ℝ) (x : V) : V :=
  ((x.1-o.1) * Real.cos θ + (x.2-o.2) * Real.sin θ,
   (x.2-o.2) * Real.cos θ - (x.1-o.1) * Real.sin θ)

def chart (o : V) (θ : ℝ) : V ≃ₜ V where
  toFun := place o θ
  invFun := undo o θ
  left_inv := by
    intro x
    ext <;> simp only [undo,place]
    · linear_combination x.1 * Real.sin_sq_add_cos_sq θ
    · linear_combination x.2 * Real.sin_sq_add_cos_sq θ
  right_inv := by
    intro x
    ext <;> simp only [undo,place]
    · linear_combination (x.1-o.1) * Real.sin_sq_add_cos_sq θ
    · linear_combination (x.2-o.2) * Real.sin_sq_add_cos_sq θ
  continuous_toFun := by unfold place; fun_prop
  continuous_invFun := by unfold undo; fun_prop

theorem interior_square (o : V) (θ : ℝ) :
    interior (square o θ) = place o θ '' (Ioo 0 1 ×ˢ Ioo 0 1) := by
  change interior (chart o θ '' (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)) =
    chart o θ '' (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1)
  rw [← Homeomorph.image_interior,interior_prod_eq,interior_Icc]

def axis (θ : ℝ) : V := (Real.cos θ, Real.sin θ)
def shift (L : ℝ) : V := (L/2,L/2)
def model (L : ℝ) (o : V) (θ : ℝ) : Tile :=
  ⟨place o θ (1/2,1/2) - shift L, axis θ⟩

theorem model_unit (L : ℝ) (o : V) (θ : ℝ) : (model L o θ).unit := by
  simp only [Tile.unit,model,axis,dot]
  linarith only [Real.sin_sq_add_cos_sq θ]

theorem realize_axis {u : V} (h : dot u u = 1) : ∃ θ, axis θ = u := by
  unfold dot at h
  have h₁ : -1 ≤ u.1 := by nlinarith [sq_nonneg u.2, sq_nonneg (u.1+1)]
  have h₂ : u.1 ≤ 1 := by nlinarith [sq_nonneg u.2, sq_nonneg (u.1-1)]
  have hc := Real.cos_arccos h₁ h₂
  have hs : Real.sin (Real.arccos u.1) = |u.2| := by
    rw [Real.sin_arccos, show 1-u.1^2 = u.2^2 by linarith, Real.sqrt_sq_eq_abs]
  rcases le_total 0 u.2 with hy|hy
  · exact ⟨Real.arccos u.1,Prod.ext hc (hs.trans (abs_of_nonneg hy))⟩
  · refine ⟨-Real.arccos u.1,Prod.ext ?_ ?_⟩
    · simpa [axis] using hc
    · simp [axis,hs,abs_of_nonpos hy]

theorem model_surjective (L : ℝ) {a : Tile} (h : a.unit) :
    ∃ o θ, model L o θ = a := by
  obtain ⟨θ,hθ⟩ := realize_axis h
  let o := a.z + shift L - place 0 θ (1/2,1/2)
  have ho : place o θ (1/2,1/2) - shift L = a.z := by
    ext <;> simp [o,place] <;> ring
  refine ⟨o,θ,?_⟩
  unfold model
  rw [ho,hθ]

theorem param (L : ℝ) (o : V) (θ r s : ℝ) :
    (model L o θ).point r s = place o θ (r+1/2,s+1/2) - shift L := by
  ext <;> simp [Tile.point,model,axis,J,place] <;> ring

theorem image_iff (L : ℝ) (o : V) (θ : ℝ) (p : V) (S : Set ℝ) :
    p + shift L ∈ place o θ '' (S ×ˢ S) ↔
    ∃ r s : ℝ, r+1/2 ∈ S ∧ s+1/2 ∈ S ∧ (model L o θ).point r s = p := by
  constructor
  · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,he⟩
    refine ⟨x-1/2,y-1/2,by simpa using hx,by simpa using hy,?_⟩
    rw [param,sub_add_cancel,sub_add_cancel,he,add_sub_cancel_right]
  · rintro ⟨r,s,hr,hs,he⟩
    rw [param] at he
    exact ⟨(r+1/2,s+1/2),⟨hr,hs⟩,sub_eq_iff_eq_add.mp he⟩

theorem mem_square (L : ℝ) (o : V) (θ : ℝ) (p : V) :
    p + shift L ∈ square o θ ↔ (model L o θ).closed p := by
  have eq (a : ℝ) : a+1/2 ∈ Icc (0:ℝ) 1 ↔ |a| ≤ 1/2 := by
    rw [mem_Icc,abs_le]
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  rw [square,image_iff]
  simp only [eq,Tile.closed]

theorem mem_interior (L : ℝ) (o : V) (θ : ℝ) (p : V) :
    p + shift L ∈ interior (square o θ) ↔ (model L o θ).inner p := by
  have eq (a : ℝ) : a+1/2 ∈ Ioo (0:ℝ) 1 ↔ |a| < 1/2 := by
    rw [mem_Ioo,abs_lt]
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  rw [interior_square,image_iff]
  simp only [eq,Tile.inner]

theorem mem_board (L : ℝ) (p : V) :
    p + shift L ∈ board L ↔ |p.1| ≤ L/2 ∧ |p.2| ≤ L/2 := by
  simp only [board,shift,mem_prod,mem_Icc,Prod.fst_add,Prod.snd_add,abs_le]
  constructor <;> rintro ⟨⟨a,b⟩,c,d⟩ <;> refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith

theorem packing_iff (L : ℝ) (o : Fin 28 → V) (θ : Fin 28 → ℝ) :
    ((∀ i, square (o i) (θ i) ⊆ board L) ∧
      ∀ i j, i ≠ j → Disjoint (interior (square (o i) (θ i)))
        (interior (square (o j) (θ j)))) ↔ Packing L (fun i => model L (o i) (θ i)) := by
  constructor
  · rintro ⟨wall,pair⟩
    refine ⟨fun i => ⟨model_unit _ _ _,?_⟩,?_⟩
    · intro p hp
      exact (mem_board L p).mp (wall i ((mem_square L _ _ p).mpr hp))
    · intro i j hij p hi hj
      exact Set.disjoint_left.mp (pair i j hij)
        ((mem_interior L _ _ p).mpr hi) ((mem_interior L _ _ p).mpr hj)
  · rintro ⟨wall,pair⟩
    constructor
    · intro i p hp
      have h := (mem_square L (o i) (θ i) (p-shift L)).mp (by simpa using hp)
      simpa using (mem_board L _).mpr ((wall i).2 _ h)
    · intro i j hij
      apply Set.disjoint_left.mpr
      intro p hi hj
      exact pair i j hij (p-shift L)
        ((mem_interior L _ _ _).mp (by simpa using hi))
        ((mem_interior L _ _ _).mp (by simpa using hj))

theorem admissible_iff (L : ℝ) : Admissible L ↔ Feasible L := by
  constructor
  · rintro ⟨o,θ,h⟩
    exact ⟨_,(packing_iff L o θ).mp h⟩
  · rintro ⟨F,hF⟩
    choose o θ he using fun i => model_surjective L (hF.1 i).1
    refine ⟨o,θ,(packing_iff L o θ).mpr ?_⟩
    rw [show (fun i => model L (o i) (θ i)) = F from funext he]
    exact hF

end Sq28.Original
