import Sq28.Arithmetic
import Sq28.Clip

/-! A real point is retained by a cycle if it is left of every edge
and its projection in any direction is attained or exceeded by a vertex.
The second property follows from the first for any cycle containing three
non-collinear vertices. No correctness assumption on the hull proposal is needed. -/
noncomputable section
namespace Sq28.Discrete

def P.v (a : P) : V := vec a.z
def wedge (u v : V) : ℝ := u.1*v.2-u.2*v.1
def atEdge (p : V) (a b : P) : ℝ := wedge (a.v-p) (b.v-p)
def gain (p f : V) (a : P) : ℝ := dot f (a.v-p)
def Left (s : Poly) (p : V) := ∀ e ∈ edges s, 0 ≤ atEdge p e.1 e.2
def Support (s : Poly) (p : V) := ∀ f : V, ∃ a ∈ s, 0 ≤ gain p f a
def Sized (s : Poly) := ∀ a ∈ s, small a = true

structure Covers (s : Poly) (p : V) : Prop where
  sized : Sized s
  left : Left s p
  support : Support s p

theorem Covers.nonempty {s : Poly} {p : V} (h : Covers s p) : s ≠ [] := by
  obtain ⟨a,ha,_⟩ := h.support 0
  rintro rfl
  simp at ha

theorem path_ends {e : Edge} {last a : P} {s : Poly} (he : e ∈ path last a s) :
    e.1 ∈ a :: s ∧ (e.2 = last ∨ e.2 ∈ s) := by
  induction s generalizing a with
  | nil => simp [path] at he; subst e; simp
  | cons b s ih =>
    rcases List.mem_cons.mp he with he|he
    · subst e; simp
    · obtain ⟨h₁,h₂⟩ := ih he
      exact ⟨List.mem_cons_of_mem _ h₁, h₂.imp_right (List.mem_cons_of_mem _)⟩

theorem ends {e : Edge} {s : Poly} (he : e ∈ edges s) : e.1 ∈ s ∧ e.2 ∈ s := by
  cases s with
  | nil => simp [edges] at he
  | cons a s =>
    obtain ⟨h,g⟩ := path_ends (last := a) (a := a) (s := s) he
    exact ⟨h,List.mem_cons.mpr g⟩

private theorem first_path {u : P} (last a : P) (s : Poly) (hu : u ∈ a :: s) :
    ∃ v, (u,v) ∈ path last a s := by
  induction s generalizing a with
  | nil => simp at hu; subst u; exact ⟨last, by simp [path]⟩
  | cons b s ih =>
    rcases List.mem_cons.mp hu with rfl|h
    · exact ⟨b,by simp [path]⟩
    · obtain ⟨v,hv⟩ := ih b h
      exact ⟨v, List.mem_cons_of_mem _ hv⟩

theorem outgoing {u : P} {s : Poly} (hu : u ∈ s) : ∃ v, (u,v) ∈ edges s := by
  cases s with
  | nil => simp at hu
  | cons a s => exact first_path a a s hu

private theorem reach_path (D : P → Prop) (last a : P) (s : Poly)
    (step : ∀ e ∈ path last a s, D e.1 → D e.2) :
    (∀ u ∈ a :: s, D u → D last) ∧ (D a → ∀ u ∈ a :: s, D u) := by
  induction s generalizing a with
  | nil => simpa [path] using And.intro (step (a,last) (by simp [path])) (fun h : D a => h)
  | cons b s ih =>
    obtain ⟨h₁,h₂⟩ := ih b (fun e he => step e (List.mem_cons_of_mem _ he))
    have ab : D a → D b := step (a,b) (by simp [path])
    constructor
    · intro u hu du
      rcases List.mem_cons.mp hu with rfl|h
      · exact h₁ b (by simp) (ab du)
      · exact h₁ u h du
    · intro da u hu
      rcases List.mem_cons.mp hu with rfl|h
      · exact da
      · exact h₂ (ab da) u h

theorem cyclic (D : P → Prop) {s : Poly} (step : ∀ e ∈ edges s, D e.1 → D e.2)
    {u : P} (hu : u ∈ s) (du : D u) : ∀ v ∈ s, D v := by
  cases s with
  | nil => simp at hu
  | cons a s =>
    obtain ⟨h₁,h₂⟩ := reach_path D a a s step
    exact h₂ (h₁ u hu du)

theorem cast_ip (a b : Z2) : (ip a b : ℝ) = dot (vec a) (vec b) := by
  simp [ip, dot, vec]

theorem cast_det (a b : Z2) : (det a b : ℝ) = wedge (vec a) (vec b) := by
  simp [det, wedge, vec]

theorem edge_orient {a b c : P} (ha : small a = true) (hb : small b = true)
    (hc : small c = true) :
    ((orient a b c).toInt : ℝ) = atEdge c.v a b := by
  rw [orient_exact ha hb hc, cast_det]
  simp [atEdge, P.v, vec]

theorem swap_edge (p : V) (a b : P) : atEdge p b a = -atEdge p a b := by
  unfold atEdge wedge
  ring

private theorem transfer {p f : V} {u a b : P}
    (hu : gain p f u < 0) (ha : gain p f a < 0) (hb : gain p f b < 0)
    (h₁ : 0 ≤ atEdge p u a) (h₂ : 0 ≤ atEdge p a b) : 0 ≤ atEdge p u b := by
  have id : gain p f a * atEdge p u b =
      gain p f u * atEdge p a b + gain p f b * atEdge p u a := by
    unfold gain dot atEdge wedge
    ring
  by_contra! h
  have hl := mul_pos_of_neg_of_neg ha h
  rw [id] at hl
  exact hl.not_ge (add_nonpos (mul_nonpos_of_nonpos_of_nonneg hu.le h₂)
    (mul_nonpos_of_nonpos_of_nonneg hb.le h₁))

theorem support_of_left {s : Poly} {p : V} (hs : Sized s) (hl : Left s p)
    (ht : triangle s = true) : Support s p := by
  intro f
  by_contra! h
  have both : ∀ a ∈ s, ∀ b ∈ s, 0 ≤ atEdge p a b := by
    intro a ha
    refine cyclic (fun b => 0 ≤ atEdge p a b) ?_ ha (by simp [atEdge,wedge,mul_comm])
    intro e he h₁
    obtain ⟨h₂,h₃⟩ := ends he
    exact transfer (h a ha) (h e.1 h₂) (h e.2 h₃) h₁ (hl e he)
  match s with
  | a :: b :: c :: t =>
    have ha : a ∈ a :: b :: c :: t := by simp
    have hb : b ∈ a :: b :: c :: t := by simp
    have hc : c ∈ a :: b :: c :: t := by simp
    have pos : 0 < atEdge c.v a b := by
      rw [← edge_orient (hs a ha) (hs b hb) (hs c hc)]
      exact Int.cast_pos.mpr (Int64.lt_iff_toInt_lt.mp (of_decide_eq_true ht))
    have id : atEdge c.v a b + atEdge p b a + atEdge p a c + atEdge p c b = 0 := by
      simp only [atEdge,wedge,Prod.fst_sub,Prod.snd_sub]
      ring
    linarith only [pos, id, both b hb a ha, both a ha c hc, both c hc b hb]
  | [] | [_] | [_,_] => simp [triangle] at ht

end Sq28.Discrete
