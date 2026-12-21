import Sq28.Plane
import Mathlib.Data.List.Sort
import Mathlib.Tactic.NormNum

/-! A finite sweep for a continuous center domain in two rotated coordinates.
Both the cutting order and the order of the squares affect cost only. -/

namespace Sq28.Global

abbrev Z2 := ℤ × ℤ

structure Frame where
  c : ℤ
  d : ℤ
  h : ℤ
  a : ℤ
  r : ℤ
  deriving Repr

namespace Frame

structure Inside (q : Frame) (x y : ℝ) : Prop where
  north : |q.c * x - q.d * y| ≤ q.h
  east : |q.d * x + q.c * y| ≤ q.h
  hor : |x| < q.a
  ver : |y| < q.a
  hc : 0 ≤ (q.c : ℝ)
  hd : 0 ≤ (q.d : ℝ)

def hit (q : Frame) (x y : ℝ) (p : Z2) : Prop :=
  |x - p.1| ≤ q.r ∧ |y - p.2| ≤ q.r

def gap (q : Frame) (l z b t : ℤ) : Bool :=
  decide (t ≤ b ∨ q.h < q.c*l - q.d*t ∨ q.c*z - q.d*b < -q.h ∨
    q.h < q.d*l + q.c*b ∨ q.d*z + q.c*t < -q.h)

theorem gap_sound {q : Frame} {x y : ℝ} (h : q.Inside x y) {l z b t : ℤ}
    (hl : (l : ℝ) ≤ x) (hz : x ≤ z) (hb : (b : ℝ) < y) (ht : y < t)
    (test : q.gap l z b t = true) : False := by
  have lo := (abs_le.mp h.north).1
  have hi := (abs_le.mp h.north).2
  have lo' := (abs_le.mp h.east).1
  have hi' := (abs_le.mp h.east).2
  simp only [gap, decide_eq_true_eq] at test
  rcases test with e | e | e | e | e
  · exact (not_lt_of_ge (show (t : ℝ) ≤ b by exact_mod_cast e)) (hb.trans ht)
  · have a : (q.h : ℝ) < q.c * (l : ℝ) - q.d * (t : ℝ) := by exact_mod_cast e
    exact a.not_ge ((sub_le_sub (mul_le_mul_of_nonneg_left hl h.hc)
      (mul_le_mul_of_nonneg_left ht.le h.hd)).trans hi)
  · have a : q.c * (z : ℝ) - q.d * (b : ℝ) < -(q.h : ℝ) := by exact_mod_cast e
    exact a.not_ge (lo.trans (sub_le_sub (mul_le_mul_of_nonneg_left hz h.hc)
      (mul_le_mul_of_nonneg_left hb.le h.hd)))
  · have a : (q.h : ℝ) < q.d * (l : ℝ) + q.c * (b : ℝ) := by exact_mod_cast e
    exact a.not_ge ((add_le_add (mul_le_mul_of_nonneg_left hl h.hd)
      (mul_le_mul_of_nonneg_left hb.le h.hc)).trans hi')
  · have a : q.d * (z : ℝ) + q.c * (t : ℝ) < -(q.h : ℝ) := by exact_mod_cast e
    exact a.not_ge (lo'.trans (add_le_add (mul_le_mul_of_nonneg_left hz h.hd)
      (mul_le_mul_of_nonneg_left ht.le h.hc)))

def column (q : Frame) (l z : ℤ) : List Z2 → ℤ → Bool
  | [], b => q.gap l z b q.a
  | p :: ps, b =>
    if p.1 - q.r ≤ l ∧ z ≤ p.1 + q.r then
      q.gap l z b (min q.a (p.2 - q.r)) &&
      q.column l z ps (max b (p.2 + q.r))
    else q.column l z ps b

theorem column_sound {q : Frame} {x y : ℝ} (h : q.Inside x y) {l z : ℤ}
    (hl : (l : ℝ) ≤ x) (hz : x ≤ z)
    (ps : List Z2) (b : ℤ) (hb : (b : ℝ) < y)
    (test : q.column l z ps b = true) : ∃ p ∈ ps, q.hit x y p := by
  induction ps generalizing b with
  | nil =>
    exact (gap_sound h hl hz hb (abs_lt.mp h.ver).2 test).elim
  | cons p ps ih =>
    rw [column] at test
    split at test
    next hx =>
      obtain ⟨ha,hc⟩ := Bool.and_eq_true_iff.mp test
      have hlow : (↑p.2 : ℝ) - q.r ≤ y := by
        by_contra! hlt
        have hy : y < (↑(min q.a (p.2 - q.r)) : ℝ) := by
          push_cast
          exact lt_min (abs_lt.mp h.ver).2 hlt
        exact gap_sound h hl hz hb hy ha
      by_cases hi : y ≤ (↑p.2 : ℝ) + q.r
      · have h1 : (↑p.1 : ℝ) - q.r ≤ l := by exact_mod_cast hx.1
        have h2 : (↑z : ℝ) ≤ (↑p.1 : ℝ) + q.r := by exact_mod_cast hx.2
        refine ⟨p,List.mem_cons_self,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith
      · have hnext : (↑(max b (p.2 + q.r)) : ℝ) < y := by
          push_cast
          exact max_lt hb (not_le.mp hi)
        obtain ⟨p',hp,hit⟩ := ih _ hnext hc
        exact ⟨p',List.mem_cons_of_mem _ hp,hit⟩
    next =>
      obtain ⟨p',hp,hit⟩ := ih b hb test
      exact ⟨p',List.mem_cons_of_mem _ hp,hit⟩

def sweep (q : Frame) (pts : List Z2) : List ℤ → ℤ → Bool
  | [], l => q.column l q.a pts (-q.a)
  | z :: zs, l => if l < z ∧ z < q.a then
      q.column l z pts (-q.a) && q.sweep pts zs z
    else q.sweep pts zs l

theorem sweep_sound {q : Frame} {x y : ℝ} (h : q.Inside x y)
    (pts : List Z2) (cuts : List ℤ) (l : ℤ) (hl : (l : ℝ) ≤ x)
    (test : q.sweep pts cuts l = true) : ∃ p ∈ pts, q.hit x y p := by
  have hb : (↑(-q.a) : ℝ) < y := by simpa using (abs_lt.mp h.ver).1
  induction cuts generalizing l with
  | nil => exact column_sound h hl (abs_lt.mp h.hor).2.le pts _ hb test
  | cons z zs ih =>
    rw [sweep] at test
    split at test
    · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp test
      rcases le_total x (z : ℝ) with hz | hz
      · exact column_sound h hl hz pts _ hb a
      · exact ih z hz b
    · exact ih l hl test

def cuts (q : Frame) (pts : List Z2) : List ℤ :=
  (pts.flatMap (fun p => [p.1 - q.r,p.1 + q.r])).insertionSort (fun a b => a ≤ b)

def check (q : Frame) (pts : List Z2) : Bool :=
  q.sweep (pts.insertionSort (fun a b => a.2 ≤ b.2)) (q.cuts pts) (-q.a)

theorem check_sound {q : Frame} {x y : ℝ} (h : q.Inside x y)
    (pts : List Z2) (test : q.check pts = true) : ∃ p ∈ pts, q.hit x y p := by
  have hl : (↑(-q.a) : ℝ) ≤ x := by simpa using (abs_lt.mp h.hor).1.le
  unfold check at test
  obtain ⟨p,hp,ok⟩ := sweep_sound h _ _ _ hl test
  exact ⟨p,(List.mem_insertionSort _).mp hp,ok⟩

end Frame
end Sq28.Global
