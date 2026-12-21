import Sq28.Combination

/-! Each nonnegative combination provides an upper bound on one signed
component of the displacement. The three integer bounds control the residual,
the quadratic cost and the sensitivity to the board side. -/
namespace Sq28
namespace Combination
abbrev Component := Fin 3

noncomputable def readCoord (p a : Tile) (j : Component) : ℝ :=
  if j.val = 0 then (displacement p a).1
  else if j.val = 1 then (displacement p a).2
  else sine p a

def unitCoeff (j : Component) : Coeff :=
  if j.val = 0 then ⟨Lin.const 2,Lin.const 0,Lin.const 0⟩
  else if j.val = 1 then ⟨Lin.const 0,Lin.const 2,Lin.const 0⟩
  else ⟨Lin.const 0,Lin.const 0,Lin.const 2⟩

theorem unitCoeff_ok (j : Component) (p a : Tile) :
    (unitCoeff j).value p a = readCoord p a j := by
  unfold unitCoeff readCoord
  split_ifs <;> simp [Coeff.value]

def initial (i : TileId) (j : Component) (b : Bool) : Field :=
  bump empty i (Coeff.mul (if b then -(10^7) else 10^7) (unitCoeff j))

theorem initial_ok (i : TileId) (j : Component) (b : Bool) (F : TileId → Tile) :
    let x := readCoord (reference i) (F i) j
    evalF (initial i j b) F = 10^7 * if b then -x else x := by
  dsimp only [initial]
  rw [eval_bump,eval_empty,Coeff.mul_val,unitCoeff_ok,zero_add]
  cases b <;> norm_num

def accepts (i : TileId) (j : Component) (b : Bool) (ls : List Hint) : Bool :=
  decide (radius (applyHints (initial i j b) ls) ≤ 2*10^16 * 1000 ∧
          expense ls ≤ 232 * 25 * 10^7 ∧ wallMass ls ≤ 199360000)

theorem signed_bound {F : TileId → Tile} {h L : ℝ} (hf : Packing L F) (hL : side t ≤ L)
    (hc : ∀ i, Close h (reference i) (F i)) {i : TileId} {j : Component}
    {b : Bool} {ls : List Hint} (ha : accepts i j b ls = true) :
    (if b then -readCoord (reference i) (F i) j else readCoord (reference i) (F i) j)
      ≤ h/10000 + 232*h^2 + 9968/1000*(L-side t) := by
  let f := initial i j b
  let g := applyHints f ls
  have raw : radius g ≤ 2*10^16 * 1000 ∧ expense ls ≤ 232 * 25 * 10^7 ∧
      wallMass ls ≤ 199360000 := of_decide_eq_true ha
  have hr : (radius g : ℝ) ≤ 2*10^16 * 1000 := by exact_mod_cast raw.1
  have he : (expense ls : ℝ) ≤ 232 * 25 * 10^7 := by exact_mod_cast raw.2.1
  have hw : (wallMass ls : ℝ) ≤ 199360000 := by exact_mod_cast raw.2.2
  have hi := (eval_radius g hc).trans (mul_le_mul_of_nonneg_right hr (hc i).nonneg)
  have lo : evalF f F - (expense ls : ℝ) / 25 * h^2 - (wallMass ls : ℝ) * (L-side t)/2 ≤
      evalF g F := eval_lower_at f ls hf hc
  unfold f at lo
  rw [initial_ok] at lo
  linarith only [hi,lo,mul_le_mul_of_nonneg_right he (sq_nonneg h),
    mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hL)]

theorem abs_strict {F : TileId → Tile} {h : ℝ} (hf : Packing (side t) F)
    (hc : ∀ i, Close h (reference i) (F i)) (hh : 0 < h)
    {i : TileId} {j : Component} {b : Bool} {ls : List Hint} (ha : accepts i j b ls = true) :
    (if b then -readCoord (reference i) (F i) j else readCoord (reference i) (F i) j) < h := by
  have bound := signed_bound hf le_rfl hc ha
  have h₂ := mul_le_mul_of_nonneg_right (hc i).small hh.le
  linarith only [hh,h₂,bound]

def AllSigned : Prop :=
  ∀ i : TileId, ∀ j : Component, ∀ b : Bool, ∃ ls, accepts i j b ls = true

theorem force_zero (cert : AllSigned) {F : TileId → Tile} {h : ℝ}
    (hf : Packing (side t) F) (hc : ∀ i, Close h (reference i) (F i))
    {i : TileId} {j : Component} (hm : |readCoord (reference i) (F i) j| = h) : h = 0 := by
  by_contra hn
  have hpos := lt_of_le_of_ne (hc i).nonneg (Ne.symm hn)
  obtain ⟨u,hu⟩ := cert i j true
  obtain ⟨v,hv⟩ := cert i j false
  have h₁ := abs_strict hf hc hpos hu
  have h₂ := abs_strict hf hc hpos hv
  simp only [ite_true, Bool.false_eq_true, ite_false] at h₁ h₂
  exact (ne_of_lt (abs_lt.mpr ⟨by linarith only [h₁],h₂⟩)) hm

end Combination
end Sq28
