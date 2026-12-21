import Sq28.Root
import Sq28.Plane

/-! Exact identities for the two frames. No condition on an unknown packing is used. -/
noncomputable section
namespace Sq28
def c := (1-t^2) / (1+t^2)
def s := 2*t / (1+t^2)
def A := side t / 2 - 1
def q := (2*c-s-1)/2
def e : V := (c,s)
def drift := A*(s-c)
def shift := q*(c+s)

theorem cs_unit : c^2+s^2 = 1 := by
  unfold c s
  have hd : 0 < 1+t^2 := by positivity
  field_simp
  ring

theorem e_unit : dot e e = 1 := by
  simpa [e,dot,sq] using cs_unit

theorem ex_unit : dot ex ex = 1 := by simp [ex, dot]

theorem parameter_A : A = (1+q)*c + (2-q)*s := by
  have h := poly_t
  unfold poly at h
  have hd := den_pos
  have hd' : 0 < 1+t^2 := by positivity
  unfold A side q c s
  apply mul_left_cancel₀ hd.ne'
  field_simp [hd.ne']
  linear_combination 2*h

theorem parameter_sum : 2*A*(c+s) = 3+2*c+s := by
  have hd := den_pos
  have hd' : 0 < 1+t^2 := by positivity
  unfold A side c s
  field_simp
  ring

theorem side_polynomial :
    (side t)^6 - 24*(side t)^5 + 212*(side t)^4 - 812*(side t)^3 +
    1025*(side t)^2 + 882*(side t) - 1615 = 0 := by
  have h := poly_t
  unfold poly at h
  have hd := den_pos
  unfold side
  apply mul_left_cancel₀ (pow_ne_zero 6 hd.ne')
  field_simp [hd.ne']
  linear_combination (-439-2656*t+7135*t^2-5380*t^3+219*t^4+1700*t^5-331*t^6)*h

private theorem cs_precise :
    (86347120081516694926 / 10^20 ≤ c ∧ c ≤ 86347120081516694927 / 10^20) ∧
    (50439814171229222676 / 10^20 ≤ s ∧ s ≤ 50439814171229222677 / 10^20) := by
  obtain ⟨a,b⟩ := t_bounds
  have u : 0 ≤ lower := by norm_num [lower]
  have v : 0 ≤ t := u.trans a
  have aa := pow_le_pow_left₀ u a 2
  have bb := pow_le_pow_left₀ v b 2
  unfold lower at a aa
  unfold upper at b bb
  have hd : 0 < 1+t^2 := by positivity
  unfold c s
  constructor <;> rw [le_div_iff₀ hd, div_le_iff₀ hd] <;>
    constructor <;> linarith only [a,b,aa,bb]

theorem c_pos : 0 < c := by linarith [cs_precise.1.1]
theorem s_pos : 0 < s := by linarith [cs_precise.2.1]
theorem c_gt_s : s < c := by linarith [cs_precise.1.1,cs_precise.2.2]

theorem side_cs : side t = (3+4*c+3*s)/(c+s) := by
  rw [eq_div_iff (add_pos c_pos s_pos).ne']
  have h := parameter_sum
  unfold A at h
  linarith

theorem frame_bounds :
    (19122223083370296 ≤ 10^16 * A ∧ 10^16 * A ≤ 19122223083370297) ∧
    (8634712008151669 ≤ 10^16 * c ∧ 10^16 * c ≤ 8634712008151670) ∧
    (5043981417122922 ≤ 10^16 * s ∧ 10^16 * s ≤ 5043981417122923) ∧
    (-6866275139393378 ≤ 10^16 * drift ∧ 10^16 * drift ≤ -6866275139393377) ∧
    (1522057352486758 ≤ 10^16 * shift ∧ 10^16 * shift ≤ 1522057352486759) := by
  obtain ⟨⟨cl,cu⟩,sl,su⟩ := cs_precise
  have hl : 191222230833702964847/10^20 ≤ A := by unfold A; linarith [side_bounds.1]
  have hu : A ≤ 191222230833702964848/10^20 := by unfold A; linarith [side_bounds.2]
  have dl := mul_le_mul hl (show 35907305910287472249/10^20 ≤ c-s by linarith)
    (by norm_num) (show 0 ≤ A by linarith)
  have du := mul_le_mul hu (show c-s ≤ 35907305910287472251/10^20 by linarith)
    (by linarith) (by norm_num)
  have ql : 11127212995902083587/10^20 ≤ q := by unfold q; linarith
  have qu : q ≤ 11127212995902083589/10^20 := by unfold q; linarith
  have tl := mul_le_mul ql (show 136786934252745917602/10^20 ≤ c+s by linarith)
    (by norm_num) (show 0 ≤ q by linarith)
  have tu := mul_le_mul qu (show c+s ≤ 136786934252745917604/10^20 by linarith)
    (by linarith) (by norm_num)
  unfold drift shift
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

end Sq28
