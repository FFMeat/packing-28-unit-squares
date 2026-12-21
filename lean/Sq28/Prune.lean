import Sq28.Bounds

/-! Removing a plane between two others requires a nonzero normal.
The signed cone test is also valid when one coefficient vanishes. -/
namespace Sq28.Discrete

def Solid (h : Wall) := good h = true ∧ h.d.z ≠ 0
def Strong (r : Fans) := ∀ h ∈ r, Solid h

theorem Strong.valid {r : Fans} (h : Strong r) : Valid r := fun w hw => (h w hw).1

theorem strong_cons {h : Wall} {r : Fans} :
    Strong (h::r) ↔ Solid h ∧ Strong r := by simp [Strong]

theorem sat_cons {h : Wall} {r : Fans} {p : V} :
    Satisfies (h::r) p ↔ h.plane.Holds p ∨ Satisfies r p := by simp [Satisfies]

private theorem scalar_ok {w : Wall} (h : Solid w) : DigitOK w.t :=
  ((good_spec w).mp h.1).2.weaken (by decide)

private theorem det_ok {u v : Wall} (h : Solid u) (k : Solid v) :
    DigitOK (cr u.d v.d) := by
  have ha := ((good_spec _).mp h.1).1
  have hb := ((good_spec _).mp k.1).1
  unfold DigitOK
  rw [cr_exact ha hb]
  exact (cr_mag ha hb).weaken (by decide)

private theorem cone (a b c : Z2) (p : V) :
    (det a c : ℝ) * dot (vec b) p =
    (det b c : ℝ) * dot (vec a) p + (det a b : ℝ) * dot (vec c) p := by
  rw [cast_det, cast_det, cast_det]
  unfold wedge dot
  ring

private theorem nonzero_coeff {a b c : Z2} (hb : b ≠ 0)
    (hz : 0 < (det a c : ℝ)) (hx : 0 ≤ (det b c : ℝ)) (hy : 0 ≤ (det a b : ℝ)) :
    0 < (det b c : ℝ) ∨ 0 < (det a b : ℝ) := by
  by_contra! h
  have xv := hx.antisymm h.1
  have yv := hy.antisymm h.2
  have hzero (p : V) : dot (vec b) p = 0 := by
    have eq := cone a b c p
    rw [← xv, ← yv, zero_mul, zero_mul, add_zero] at eq
    exact (mul_eq_zero.mp eq).resolve_left hz.ne'
  have x := hzero ex
  have y := hzero ey
  rw [dot_comm, ex_dot] at x
  rw [dot_comm, ey_dot] at y
  exact hb (Prod.ext (Int.cast_eq_zero.mp x) (Int.cast_eq_zero.mp y))

theorem redundant_sound {u v w : Wall} {p : V}
    (hu : Solid u) (hv : Solid v) (hw : Solid w)
    (h : redundant u v w = true) (hp : v.plane.Holds p) :
    u.plane.Holds p ∨ w.plane.Holds p := by
  have ha := ((good_spec _).mp hu.1).1
  have hb := ((good_spec _).mp hv.1).1
  have hc := ((good_spec _).mp hw.1).1
  simp only [redundant,Bool.and_eq_true,decide_eq_true_eq,Int64.lt_iff_toInt_lt,
    Int64.le_iff_toInt_le,Int64.toInt_zero] at h
  obtain ⟨⟨hz,hx,hy⟩,hcmp⟩ := h
  rw [dominant_exact (scalar_ok hv) (det_ok hu hw) (scalar_ok hu) (det_ok hv hw)
    (scalar_ok hw) (det_ok hu hv)] at hcmp
  rw [cr_exact ha hc] at hz hcmp
  rw [cr_exact hb hc] at hx hcmp
  rw [cr_exact ha hb] at hy hcmp
  have hz' : 0 < (det u.d.z w.d.z : ℝ) := Int.cast_pos.mpr hz
  have hx' : 0 ≤ (det v.d.z w.d.z : ℝ) := Int.cast_nonneg hx
  have hy' : 0 ≤ (det u.d.z v.d.z : ℝ) := Int.cast_nonneg hy
  have hcmp' : (u.t.toInt:ℝ)*det v.d.z w.d.z + (w.t.toInt:ℝ)*det u.d.z v.d.z ≤
      (v.t.toInt:ℝ)*det u.d.z w.d.z := by exact_mod_cast hcmp
  have id := cone u.d.z v.d.z w.d.z p
  by_contra! hn
  unfold Plane.Holds Wall.plane at hn hp
  dsimp only at hn hp
  simp only [not_le] at hn
  have hvp := mul_le_mul_of_nonneg_right hp hz'.le
  rcases nonzero_coeff hv.2 hz' hx' hy' with hpos|hpos
  · linarith only [id,hcmp',hvp,mul_lt_mul_of_pos_right hn.1 hpos,
      mul_le_mul_of_nonneg_right hn.2.le hy']
  · linarith only [id,hcmp',hvp,mul_le_mul_of_nonneg_right hn.1.le hx',
      mul_lt_mul_of_pos_right hn.2 hpos]

theorem push_sound {w : Wall} {r : Fans} (hw : Solid w) (hr : Strong r) :
    Strong (pushWall w r) ∧ ∀ p : V, Satisfies (w::r) p → Satisfies (pushWall w r) p := by
  induction r with
  | nil => exact ⟨strong_cons.mpr ⟨hw,hr⟩,fun _ h => h⟩
  | cons v t ih =>
    cases t with
    | nil => exact ⟨strong_cons.mpr ⟨hw,hr⟩,fun _ h => h⟩
    | cons u s =>
      obtain ⟨hv,hus⟩ := strong_cons.mp hr
      obtain ⟨h₁,h₂⟩ := ih hus
      rw [pushWall]
      split
      · rename_i red
        refine ⟨h₁,?_⟩
        intro p h
        apply h₂
        simp only [sat_cons] at h ⊢
        rcases h with h|h|h
        · exact .inl h
        · rcases redundant_sound (strong_cons.mp hus).1 hv hw red h with h|h
          · exact .inr (.inl h)
          · exact .inl h
        · exact .inr h
      · exact ⟨strong_cons.mpr ⟨hw,hr⟩,fun _ h => h⟩

end Sq28.Discrete
