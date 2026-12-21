import Sq28.Global.Capture

/-! Match each tile of the algebraic design to a distinct active marker.
The exact center lies within four scaled units of the rounded input. -/
namespace Sq28.Global
open Sq28.Discrete (refPos refMask upright around)

def bySector : Array Label := #[
  0,1,2,5,17,11,22,
  4,10,15,3,13,8,6,
  31,30,29,26,14,20,9,
  27,21,16,28,18,23,25]

def idx (i : Fin 28) : Label :=
  bySector[i.val]'(by change i.val < 28; exact i.isLt)

def closeCenter (u : Lin) (z : ℤ) : Bool :=
  Lin.absOK (Lin.const 4) ((2000000:ℤ) • u - Lin.const z)

def matchTest (i : Fin 28) : Bool :=
  let label := idx i
  let d := Design.ref i
  let p := refPos label
  refMask label && (upright label == !d.tilted) &&
    closeCenter d.x p.1 && closeCenter d.y p.2

theorem idx_inj : Function.Injective idx := by
  have t : ∀ i j : Fin 28, idx i = idx j → i = j := by decide +kernel
  exact fun _ _ => t _ _

theorem match_all : ∀ i, matchTest i = true := by decide +kernel

theorem match_fields (i : Fin 28) :
    refMask (idx i) = true ∧ upright (idx i) = (!(Design.ref i).tilted) ∧
      closeCenter (Design.ref i).x (refPos (idx i)).1 = true ∧
      closeCenter (Design.ref i).y (refPos (idx i)).2 = true := by
  simpa only [matchTest,Bool.and_eq_true,beq_iff_eq,and_assoc] using match_all i

noncomputable section

theorem close_sound {u : Lin} {z : ℤ} (h : closeCenter u z = true) :
    |2000000 * u.val - z| ≤ 4 := by
  have hh := Lin.abs_sound h
  simpa only [Lin.val_const,Lin.val_sub,Lin.val_zsmul,Int.cast_ofNat] using hh

theorem coordinate {z : ℤ} {u : Lin} {x : ℝ} (h : closeCenter u z = true)
    (lo : ((z - 7996 : ℤ) : ℝ) ≤ 4000000*x)
    (hi : 4000000*x ≤ ((z + 7996 : ℤ) : ℝ)) :
    |x - u.val/2| ≤ 1/250 := by
  obtain ⟨hl,hr⟩ := abs_le.mp (close_sound h)
  push_cast at lo hi
  rw [abs_le]
  constructor <;> linarith only [hl,hr,lo,hi]

theorem inside_center (i : Fin 28) {x : Tile}
    (h : (around (refPos (idx i)) 7996).Has (center x)) :
    |x.z.1 - (reference i).z.1| ≤ 1/250 ∧ |x.z.2 - (reference i).z.2| ≤ 1/250 := by
  obtain ⟨_,_,hx,hy⟩ := match_fields i
  exact ⟨coordinate hx h.1 h.2.1, coordinate hy h.2.2.1 h.2.2.2⟩

theorem take_active {L : ℝ} {F : Label → Tile} (h : Placed L refMask F) :
    Packing L (fun i => F (idx i)) := by
  have ok (i) := (match_fields i).1
  exact ⟨fun i => ⟨h.unit _ (ok i),h.fits _ (ok i)⟩,
    fun i j ne => h.apart _ _ (ok i) (ok j) (fun e => ne (idx_inj e))⟩

end
end Sq28.Global
