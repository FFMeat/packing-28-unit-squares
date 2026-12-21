import Sq28.Interface

/-! From arbitrary separation to the four signed edge normals of either tile.

Sweep the vector n + k • J n. The support is affine up to the first zero of
a component in either frame. At one of the two endpoints the gap cannot
decrease. This proof uses only real arithmetic after separation. -/
noncomputable section
namespace Sq28
namespace Axes

def aligned (u n : V) := dot n u = 0 ∨ dot n (J u) = 0

def path (n : V) (k : ℝ) := n + k • J n

theorem path_ne {n : V} (hn : n ≠ 0) (k : ℝ) : path n k ≠ 0 := by
  intro h
  have h₀ := congrArg (dot n) h
  simp [path] at h₀
  unfold dot at h₀
  have := mul_self_nonneg n.1
  have := mul_self_nonneg n.2
  apply hn
  ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> nlinarith

theorem rescale {a b : Tile} {n u : V} (hu : dot u u = 1) (hn : n ≠ 0)
    (h : Separates a b n) (ha : aligned u n) :
    ∃ v, Axis u v ∧ Separates a b v := by
  obtain ⟨w,k,hw,hk⟩ : ∃ w : V, ∃ k : ℝ, (w = u ∨ w = J u) ∧ n = k • w := by
    have e := decomp hu n
    rw [dot_comm u n,dot_comm (J u) n] at e
    rcases ha with hx|hy
    · rw [hx,zero_smul,zero_add] at e
      exact ⟨J u,_,Or.inr rfl,e.symm⟩
    · rw [hy,zero_smul,add_zero] at e
      exact ⟨u,_,Or.inl rfl,e.symm⟩
  have hz : k ≠ 0 := by intro h₀; apply hn; simp [hk,h₀]
  rcases lt_or_gt_of_ne hz with hneg|hpos
  · refine ⟨-w,?_,?_⟩
    · rcases hw with rfl|rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr rfl))
    · have ht := h.pos_smul (inv_pos.mpr (neg_pos.mpr hneg))
      rw [hk,smul_smul,inv_neg,neg_mul,inv_mul_cancel₀ hz,neg_one_smul] at ht
      exact ht
  · refine ⟨w,?_,?_⟩
    · exact hw.elim Or.inl (fun h₀ => Or.inr (Or.inr (Or.inl h₀)))
    · have ht := h.pos_smul (inv_pos.mpr hpos)
      rw [hk,smul_smul,inv_mul_cancel₀ hz,one_smul] at ht
      exact ht

private theorem factor {v t : ℝ} (h : (v < 0 ∧ v ≤ t) ∨ (0 < v ∧ t ≤ v)) :
    0 ≤ 1 - t/v := by
  rw [sub_nonneg]
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · rw [div_le_iff_of_neg a,one_mul]; exact b
  · rw [div_le_iff₀ a,one_mul]; exact b

private theorem section_abs {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ l r m : ℝ, l < 0 ∧ 0 < r ∧
      (x-l*y=0 ∨ y+l*x=0) ∧ (x-r*y=0 ∨ y+r*x=0) ∧
      ∀ k : ℝ, l ≤ k → k ≤ r →
        (|x-k*y|+|y+k*x|)/2 = (|x|+|y|)/2 + k*m := by
  let p := x/y
  let q := -y/x
  have hpq : p*q = -1 := by unfold p q; field_simp
  have hsign := mul_neg_iff.mp (show p*q < 0 by linarith)
  have ep : x-p*y = 0 := by unfold p; field_simp; ring
  have eq : y+q*x = 0 := by unfold q; field_simp; ring
  have e₁ (k : ℝ) : x-k*y = x*(1-k/p) := by unfold p; field_simp
  have e₂ (k : ℝ) : y+k*x = y*(1-k/q) := by unfold q; field_simp; ring
  let m := -(|x|/p + |y|/q)/2
  have hline (k : ℝ) (a : 0 ≤ 1-k/p) (b : 0 ≤ 1-k/q) :
      (|x-k*y|+|y+k*x|)/2 = (|x|+|y|)/2 + k*m := by
    rw [e₁,e₂,abs_mul,abs_mul,abs_of_nonneg a,abs_of_nonneg b]
    unfold m
    ring
  rcases hsign with ⟨hpp,hqn⟩|⟨hpn,hqp⟩
  · refine ⟨q,p,m,hqn,hpp,Or.inr eq,Or.inl ep,?_⟩
    intro k hk hk'
    exact hline k (factor (Or.inr ⟨hpp,hk'⟩)) (factor (Or.inl ⟨hqn,hk⟩))
  · refine ⟨p,q,m,hpn,hqp,Or.inl ep,Or.inr eq,?_⟩
    intro k hk hk'
    exact hline k (factor (Or.inl ⟨hpn,hk⟩)) (factor (Or.inr ⟨hqp,hk'⟩))

theorem section_width {u n : V} (h : ¬aligned u n) :
    ∃ l r m : ℝ, l < 0 ∧ 0 < r ∧ aligned u (path n l) ∧ aligned u (path n r) ∧
    ∀ k, l ≤ k → k ≤ r → width u (path n k) = width u n + k*m := by
  obtain ⟨hx,hy⟩ := not_or.mp h
  obtain ⟨l,r,m,hl,hr,al,ar,hk⟩ := section_abs hx hy
  have p (z : ℝ) : dot (path n z) u = dot n u - z*dot n (J u) := by
    rw [path,add_dot,smul_dot,dot_J,mul_neg,sub_eq_add_neg]
  have q (z : ℝ) : dot (path n z) (J u) = dot n (J u) + z*dot n u := by
    rw [path,add_dot,smul_dot,dot_JJ]
  refine ⟨l,r,m,hl,hr,?_,?_,?_⟩
  · rw [aligned,p,q]; exact al
  · rw [aligned,p,q]; exact ar
  · intro k h₁ h₂
    rw [width,width,p,q]
    exact hk k h₁ h₂

theorem choose_endpoint {a b : Tile} {n : V} (h : Separates a b n) (hn : n ≠ 0)
    (ha : ¬ aligned a.u n) (hb : ¬ aligned b.u n) :
    ∃ v, v ≠ 0 ∧ Separates a b v ∧ (aligned a.u v ∨ aligned b.u v) := by
  obtain ⟨l,r,m,hl,hr,al,ar,pa⟩ := section_width ha
  obtain ⟨L,R,M,hL,hR,bL,bR,pb⟩ := section_width hb
  let w := dot (J n) (b.z-a.z) - m - M
  obtain ⟨k,lk,kr,lk',kr',hk,ak⟩ : ∃ k : ℝ, l ≤ k ∧ k ≤ r ∧ L ≤ k ∧ k ≤ R ∧
      0 ≤ k*w ∧ (aligned a.u (path n k) ∨ aligned b.u (path n k)) := by
    rcases le_total 0 w with hw|hw
    · rcases le_total r R with h'|h'
      · exact ⟨r,hl.le.trans hr.le,le_rfl,hL.le.trans hr.le,h',
          mul_nonneg hr.le hw,Or.inl ar⟩
      · exact ⟨R,hl.le.trans hR.le,h',hL.le.trans hR.le,le_rfl,
          mul_nonneg hR.le hw,Or.inr bR⟩
    · rcases le_total l L with h'|h'
      · exact ⟨L,h',hL.le.trans hr.le,le_rfl,hL.le.trans hR.le,
          mul_nonneg_of_nonpos_of_nonpos hL.le hw,Or.inr bL⟩
      · exact ⟨l,le_rfl,hl.le.trans hr.le,h',hl.le.trans hR.le,
          mul_nonneg_of_nonpos_of_nonpos hl.le hw,Or.inl al⟩
  refine ⟨path n k,path_ne hn k,?_,ak⟩
  unfold Separates at h ⊢
  rw [pa k lk kr, pb k lk' kr', path,add_dot,smul_dot]
  unfold w at hk
  linarith only [h,hk]

end Axes

open Axes in
theorem axis_separation : AxisSeparation := by
  intro a b ha hb hab
  obtain ⟨n,hn,h⟩ := exists_separation ha hb hab
  obtain ⟨v,hv,h',hv'⟩ : ∃ v, v ≠ 0 ∧ Separates a b v ∧
      (aligned a.u v ∨ aligned b.u v) := by
    by_cases hax : aligned a.u n
    · exact ⟨n,hn,h,Or.inl hax⟩
    by_cases hbx : aligned b.u n
    · exact ⟨n,hn,h,Or.inr hbx⟩
    exact choose_endpoint h hn hax hbx
  rcases hv' with hv'|hv'
  · obtain ⟨w,hw,sep⟩ := rescale ha hv h' hv'
    exact ⟨w,Or.inl hw,sep⟩
  · obtain ⟨w,hw,sep⟩ := rescale hb hv h' hv'
    exact ⟨w,Or.inr hw,sep⟩

end Sq28
