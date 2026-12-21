import Sq28.Global.Sweep

namespace Sq28.Global

/-- Coordinates in units of 1/4000000, centered at the board center. -/
def marks : List Z2 := [
  (-7656000, -7916900),
  (-3828000, -7916900),
  (0, -7916900),
  (3828000, -7916900),
  (7656000, -7916900),
  (-9570000, -4412900),
  (-5742000, -4412900),
  (-1914000, -4412900),
  (1914000, -4412900),
  (5742000, -4412900),
  (9570000, -4412900),
  (-7656000, -908900),
  (-3828000, -908900),
  (0, -908900),
  (3828000, -908900),
  (7656000, -908900),
  (-7656000, 908900),
  (-3828000, 908900),
  (0, 908900),
  (3828000, 908900),
  (7656000, 908900),
  (-9570000, 4412900),
  (-5742000, 4412900),
  (-1914000, 4412900),
  (1914000, 4412900),
  (5742000, 4412900),
  (9570000, 4412900),
  (-7656000, 7916900),
  (-3828000, 7916900),
  (0, 7916900),
  (3828000, 7916900),
  (7656000, 7916900)]

def transform (c d : ℤ) (p : Z2) : Z2 := (c*p.1 + d*p.2, c*p.2 - d*p.1)

def boundH (c d e w : ℤ) : ℤ :=
  min (e*9648900) (e*11648900 - 2000000*(c+d) + (4000000*w*e+2047)/2048) * e

def frame (c d e w : ℤ) : Frame :=
  let h := boundH c d e w
  ⟨c,d,h,h*(c+d)/(e*e)+1,1998000*e*2048/(2048+w)⟩

def trigC (m : ℤ) : ℤ := 4096^2 - m^2
def trigD (m : ℤ) : ℤ := 8192*m
def trigE (m : ℤ) : ℤ := 4096^2 + m^2

/-- Each rounded bound is checked directly in the direction needed. -/
def certified (c d e w : ℤ) (q : Frame) : Bool :=
  decide (q.c = c ∧ q.d = d ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 < e ∧
    0 ≤ q.r ∧ q.r*(2048+w) ≤ 1998000*e*2048 ∧
    q.h*(c+d) < e^2*q.a ∧
    (9648900*e^2 ≤ q.h ∨
     e*(2048*(11648900*e - 2000000*(c+d)) + 4000000*w*e) ≤ 2048*q.h))

def runCell (l z : ℤ) : Bool :=
  let c := trigC (l+z)
  let d := trigD (l+z)
  let e := trigE (l+z)
  let q := frame c d e (z-l)
  decide (0 ≤ l ∧ l < z ∧ z ≤ 2048) &&
    certified c d e (z-l) q && q.check (marks.map (transform c d))

def runRange (z : ℤ) : List ℤ → ℤ → Bool
  | [], l => decide (l = z)
  | k :: ks, l => runCell l k && runRange z ks k

def Covers (l z : ℤ) : Prop :=
  ∀ x : ℝ, (l : ℝ) ≤ x → x ≤ z →
    ∃ a b : ℤ, (a : ℝ) ≤ x ∧ x ≤ b ∧ runCell a b = true

theorem cell_edges {l z : ℤ} (h : runCell l z = true) :
    0 ≤ l ∧ l < z ∧ z ≤ 2048 := by
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

theorem range_cover (l z : ℤ) (ks : List ℤ) (ne : ks ≠ [])
    (h : runRange z ks l = true) : Covers l z := by
  intro x hl hz
  induction ks generalizing l with
  | nil => contradiction
  | cons k ks ih =>
    rw [runRange] at h
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    rcases le_or_gt x (k : ℝ) with hk|hk
    · exact ⟨l,k,hl,hk,a⟩
    · have notnil : ks ≠ [] := by
        rintro rfl
        simp only [runRange,decide_eq_true_eq] at b
        exact hk.not_ge (b.symm ▸ hz)
      exact ih k notnil b hk.le

theorem combine {l m z : ℤ} (a : Covers l m) (b : Covers m z) : Covers l z := by
  intro x hl hz
  rcases le_total x (m : ℝ) with h|h
  · exact a x hl h
  · exact b x h hz

end Sq28.Global
