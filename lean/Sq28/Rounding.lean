import Sq28.Interpolate
import Sq28.Ratios
import Sq28.Enclosure

/-! The entire closed interpolation point is covered by the four
corners of the unit lattice cell produced by the checker. -/
noncomputable section
namespace Sq28.Discrete

def Ratio.X (w : Ratio) : ℝ := w.x.toInt
def Ratio.Y (w : Ratio) : ℝ := w.y.toInt

theorem Proper.x {w : Ratio} (h : Proper w) : 0 < w.X := Int.cast_pos.mpr h.xpos
theorem Proper.y {w : Ratio} (h : Proper w) : 0 ≤ w.Y := Int.cast_nonneg h.ynonneg
theorem Proper.pos {w : Ratio} (h : Proper w) : 0 < w.X+w.Y := add_pos_of_pos_of_nonneg h.x h.y

def along (w : Ratio) (a b : ℝ) : ℝ := (w.Y*a + w.X*b)/(w.X+w.Y)
def crossing (w : Ratio) (a b : P) : V := (along w a.v.1 b.v.1,along w a.v.2 b.v.2)

private theorem round_coord {w : Ratio} {a b : Int64} (hw : Proper w)
    (ha : Mag 16777216 a.toInt) (hb : Mag 16777216 b.toInt) :
    let z := a + interpolate w.x (b-a) (w.x+w.y)
    (z.toInt : ℝ) ≤ along w a.toInt b.toInt ∧
      along w a.toInt b.toInt ≤ ((z+1).toInt : ℝ) := by
  have hx := hw.xpos
  have hy := hw.ynonneg
  have hX := hw.xle
  have hY := hw.yle
  have hd : (w.x+w.y).toInt = w.x.toInt+w.y.toInt := by
    rw [Int64.toInt_add]
    apply Int.bmod_eq_of_le <;> norm_num <;> omega
  have hδ : (b-a).toInt = b.toInt-a.toInt := by
    rw [Int64.toInt_sub]
    exact (hb.sub ha).exact (by decide)
  have ht : Mag 33554432 (b-a).toInt := hδ.symm ▸ (hb.sub ha)
  have hs : w.x.toInt ≤ (w.x+w.y).toInt := by omega
  have hp : 0 < (w.x+w.y).toInt := by omega
  have he : (w.x+w.y).toInt ≤ 144115188075855872 := by omega
  have hi := interpolate_exact hx.le hs hp he ht
  have hq := quotient_bound hx.le hs ht hp
  rw [hδ,hd] at hi hq
  let k := w.x.toInt*(b.toInt-a.toInt)/(w.x.toInt+w.y.toInt)
  have hz : (a + interpolate w.x (b-a) (w.x+w.y)).toInt = a.toInt+k := by
    rw [Int64.toInt_add, hi]
    exact (ha.add hq).exact (by decide)
  have hz' : (a + interpolate w.x (b-a) (w.x+w.y)+1).toInt = a.toInt+k+1 := by
    rw [Int64.toInt_add,hz,Int64.toInt_one]
    exact ((ha.add hq).add (show Mag 1 1 by unfold Mag; decide)).exact (by decide)
  have hf := (Int.ediv_eq_iff_of_pos (x := w.x.toInt*(b.toInt-a.toInt))
    (k := w.x.toInt+w.y.toInt) (by omega)).mp (show _ = k from rfl)
  dsimp only
  rw [hz,hz',along,le_div_iff₀ hw.pos,div_le_iff₀ hw.pos]
  unfold Ratio.X Ratio.Y
  constructor
  · exact_mod_cast (show (a.toInt+k)*(w.x.toInt+w.y.toInt) ≤
      w.y.toInt*a.toInt + w.x.toInt*b.toInt by linarith only [hf.1])
  · exact_mod_cast (show w.y.toInt*a.toInt + w.x.toInt*b.toInt ≤
      (a.toInt+k+1)*(w.x.toInt+w.y.toInt) by linarith only [hf.2])

theorem cell_support {w : Ratio} {a b : P} (hw : Proper w)
    (ha : small a = true) (hb : small b = true) :
    let c := rounded a b w
    Support (corners c ⟨c.x+1,c.y+1⟩) (crossing w a b) := by
  obtain ⟨ax,ay⟩ := (small_spec _).mp ha
  obtain ⟨bx,by'⟩ := (small_spec _).mp hb
  obtain ⟨h₁,h₂⟩ := round_coord hw ax bx
  obtain ⟨h₃,h₄⟩ := round_coord hw ay by'
  exact corner_support h₁ h₂ h₃ h₄

theorem crossing_gain {w : Ratio} (hw : Proper w) (p f : V) (a b : P) :
    (w.X+w.Y)*(dot f (crossing w a b)-dot f p) =
      w.X*gain p f b + w.Y*gain p f a := by
  have hx : (w.X+w.Y)*along w a.v.1 b.v.1 = w.Y*a.v.1+w.X*b.v.1 :=
    mul_div_cancel₀ _ hw.pos.ne'
  have hy : (w.X+w.Y)*along w a.v.2 b.v.2 = w.Y*a.v.2+w.X*b.v.2 :=
    mul_div_cancel₀ _ hw.pos.ne'
  simp only [gain,crossing,dot,Prod.fst_sub,Prod.snd_sub]
  linear_combination f.1*hx + f.2*hy

theorem rounded_neg {w : Ratio} {a b : P} {p f : V} (hw : Proper w)
    (ha : small a = true) (hb : small b = true)
    (h : let c := rounded a b w
         ∀ v ∈ corners c ⟨c.x+1,c.y+1⟩, gain p f v < 0) :
    w.X*gain p f b + w.Y*gain p f a < 0 := by
  obtain ⟨v,hv,hs⟩ := cell_support hw ha hb f
  have hg := h v hv
  rw [gain, dot_sub] at hs hg
  rw [← crossing_gain hw]
  exact mul_neg_of_pos_of_neg hw.pos (by linarith only [hg,hs])

end Sq28.Discrete
