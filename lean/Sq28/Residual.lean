import Sq28.Motion

/-! Remainders for a moving material point, measured on a moving normal. -/
namespace Sq28
namespace Close

variable {p a : Tile} {h : ℝ} {x n n' : V}

theorem expansion (p a : Tile) (x n n' : V) :
    dot n' (imagePt p a x - x) - linPt p a x n =
      dot (n'-n) (displacement p a) +
      sine p a * dot (n'-n) (J (x-p.z)) -
      (1-cosine p a) * dot n' (x-p.z) := by
  simp only [imagePt,linPt,displacement,rotate,dot_sub,dot_add,dot_smul,sub_dot]
  ring

theorem cosine_err (H : Close h p a) (hx : p.closed x) (hu : dot n' n' = 1) :
    |(1-cosine p a) * dot n' (x-p.z)| ≤ 9/25*h^2 := by
  rw [abs_mul,abs_of_nonneg H.loss.1]
  have h₁ := (Short.unit hu).dot_le (tile_radius H.original hx)
  have h₂ := mul_le_mul H.loss.2 h₁ (abs_nonneg _) (by positivity)
  nlinarith only [h₂,sq_nonneg h]

theorem fixed_err (H : Close h p a) (hx : p.closed x) (hn : dot n n = 1) :
    |dot n (imagePt p a x - x) - linPt p a x n| ≤ 9/25*h^2 := by
  rw [expansion]
  simpa using H.cosine_err hx hn

theorem moving_err (H : Close h p a) (hx : p.closed x)
    (hn' : dot n' n' = 1) (hn : Short (n'-n) (1001/1000*h)) :
    |dot n' (imagePt p a x - x) - linPt p a x n| ≤ 5/2*h^2 := by
  have h₁ := hn.dot_le H.shift_short
  have h₂ := hn.dot_le (tile_radius H.original hx).turn
  have h₃ := mul_le_mul H.si h₂ (abs_nonneg _) H.nonneg
  have h₄ := H.cosine_err hx hn'
  rw [expansion]
  refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) h₄ |>.trans ?_)
  rw [abs_mul]
  nlinarith only [h₁,h₃,sq_nonneg h]

theorem moved_bound (H : Close h p a) (hx : p.closed x) (hn : dot n n = 1) :
    |dot n (imagePt p a x - x)| ≤ 3*h := by
  have h₁ := (Short.unit hn).dot_le H.shift_short
  have h₂ := (Short.unit hn).dot_le (tile_radius H.original hx).turn
  have h₃ := mul_le_mul H.si h₂ (abs_nonneg _) H.nonneg
  have h₄ := H.fixed_err hx hn
  have h₅ := abs_sub_abs_le_abs_sub (dot n (imagePt p a x - x)) (linPt p a x n)
  have h₆ : |linPt p a x n| ≤ 1 * (1415/1000*h) + h*(1*(708/1000)) := by
    unfold linPt
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add h₁ h₃
  nlinarith only [h₄,h₅,h₆,mul_le_mul_of_nonneg_right H.small H.nonneg,H.nonneg]

end Close

def GapOK (p q : Tile) (n : V) : Prop :=
  ∀ m, (Axis p.u m ∨ Axis q.u m) → m = n ∨
    dot m (q.z-p.z) - width p.u m - width q.u m ≤ -1/10

namespace Close
variable {p a q b : Tile} {h : ℝ} {x n m n' : V}

theorem slack_impossible (hp : Close h p a) (hq : Close h q b)
    (px : p.closed x) (qx : q.closed x)
    (hn' : dot n' n' = 1)
    (hd : Short (n'-m) (1001/1000*h)) (sep : Separates a b n') :
    -1/10 < dot m (q.z-p.z) - width p.u m - width q.u m := by
  let u := p.tip m 1
  let v := q.tip (-m) 1
  have pu : p.closed u := p.tip_closed m
  have qv : q.closed v := q.tip_closed (-m)
  have h₀ := sep.material (hp.material pu) (hq.material qv)
  have h₁ := (abs_le.mp (hp.moved_bound pu hn')).1
  have h₂ := (abs_le.mp (hq.moved_bound qv hn')).2
  have h₃ := (abs_le.mp (hd.dot_le (enclosed_diameter hp.original hq.original px qx pu qv))).2
  have h₄ : dot m u = dot m p.z + width p.u m := by
    unfold u; rw [Tile.tip_dot,one_mul]
  have h₅ : -dot m v = -dot m q.z + width q.u m := by
    have hv := q.tip_dot (-m) 1
    rw [neg_dot,neg_dot,width_neg,one_mul] at hv
    exact hv
  simp only [dot_sub,sub_dot] at h₀ h₁ h₂ h₃ ⊢
  linarith only [hp.small,h₀,h₁,h₂,h₃,h₄,h₅]

theorem force_normal (hp : Close h p a) (hq : Close h q b)
    (px : p.closed x) (qx : q.closed x) (gap : GapOK p q n) (sep : Apart a b) :
    ∃ v, Separates a b v ∧ dot v v = 1 ∧ Short (v-n) (1001/1000*h) := by
  obtain ⟨v,hv,hs⟩ := axis_separation hp.actual hq.actual sep
  obtain ⟨m,hm,hd,hw⟩ : ∃ m, (Axis p.u m ∨ Axis q.u m) ∧
      Short (v-m) (1001/1000*h) ∧ dot v v = 1 := by
    rcases hv with hv|hv
    · obtain ⟨m,hm,rfl⟩ := hp.pull_axis hv
      exact ⟨m,Or.inl hm,hp.normal_shift (hm.norm hp.original),hv.norm hp.actual⟩
    · obtain ⟨m,hm,rfl⟩ := hq.pull_axis hv
      exact ⟨m,Or.inr hm,hq.normal_shift (hm.norm hq.original),hv.norm hq.actual⟩
  rcases gap m hm with rfl|bad
  · exact ⟨v,hs,hw,hd⟩
  · exact False.elim ((not_lt_of_ge bad) (slack_impossible hp hq px qx hw hd hs))

theorem pair_row (hp : Close h p a) (hq : Close h q b)
    (px : p.closed x) (qx : q.closed x) (gap : GapOK p q n) (sep : Apart a b) :
    -(5*h^2) ≤ linPt q b x n - linPt p a x n := by
  obtain ⟨v,hs,hu,hd⟩ := force_normal hp hq px qx gap sep
  have h₁ := hs.material (hp.material px) (hq.material qx)
  have h₂ := (abs_le.mp (hp.moving_err px hu hd)).1
  have h₃ := (abs_le.mp (hq.moving_err qx hu hd)).2
  rw [dot_sub] at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃]

theorem wall_row_at {L : ℝ} (hp : Close h p a) (px : p.closed x)
    (hn : Axis ex n) (wall : dot n x = side t / 2) (fit : a.fits L) :
    -(9/25*h^2) - (L-side t)/2 ≤ -linPt p a x n := by
  have h₁ := (abs_le.mp (hp.fixed_err px (hn.norm ex_unit))).1
  have h₂ := fit _ (hp.material px)
  have h₃ : dot n (imagePt p a x) ≤ L/2 := by
    obtain ⟨a₁,a₂⟩ := abs_le.mp h₂.1
    obtain ⟨b₁,b₂⟩ := abs_le.mp h₂.2
    rcases hn with hn|hn|hn|hn <;> rw [hn] <;> simp [dot,ex,J] <;> linarith
  rw [dot_sub] at h₁
  linarith only [wall,h₁,h₃]

theorem wall_row (hp : Close h p a) (px : p.closed x)
    (hn : Axis ex n) (wall : dot n x = side t / 2) (fit : a.fits (side t)) :
    -(9/25*h^2) ≤ -linPt p a x n := by
  simpa using hp.wall_row_at px hn wall fit

end Close
end Sq28
