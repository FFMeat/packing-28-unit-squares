import Sq28.Global.Canonical

/-! Mirror a packing and its selected nearest markers simultaneously.
Changing a square's chosen axis does not change any of its occupied points. -/
noncomputable section
namespace Sq28.Global

def mirror {R : Type} [Neg R] (k : Sym) (v : R × R) : R × R :=
  match k.val with
  | 0 => v
  | 1 => (-v.1,v.2)
  | 2 => (-v.1,-v.2)
  | _ => (v.1,-v.2)

theorem marker_table : ∀ i : Label, Discrete.marks i = point i := by decide +kernel

theorem mirror_table : ∀ k : Sym, ∀ i : Label, point (perm k i) = mirror k (point i) := by
  decide +kernel

theorem mirror_point (k : Sym) (i : Label) :
    vec (point (perm k i)) = mirror k (vec (point i)) := by
  rw [mirror_table]
  fin_cases k <;> simp [mirror,vec]

theorem mirror_mirror (k : Sym) (v : V) : mirror k (mirror k v) = v := by
  fin_cases k <;> simp [mirror]

theorem mirror_sub (k : Sym) (u x : V) :
    mirror k (u-x) = mirror k u - mirror k x := by
  fin_cases k <;> ext <;> simp [mirror] <;> ring

theorem mirror_smul (k : Sym) (a : ℝ) (x : V) :
    mirror k (a • x) = a • mirror k x := by
  fin_cases k <;> ext <;> simp [mirror]

theorem mirror_dot (k : Sym) (u x : V) :
    dot (mirror k u) (mirror k x) = dot u x := by
  fin_cases k <;> simp [mirror,dot]

theorem mirror_box (k : Sym) (u x : V) :
    boxNorm (mirror k u) (mirror k x) = boxNorm u x := by
  rw [boxNorm,boxNorm,mirror_dot]
  have e : |dot (J (mirror k u)) (mirror k x)| = |dot (J u) x| := by
    fin_cases k <;> norm_num [mirror,J,dot]
    all_goals
      rw [← abs_neg (-(u.2 * x.1) + u.1 * x.2)]
      congr 1
      ring
  rw [e]

def reflected (k : Sym) (a : Tile) : Tile := ⟨mirror k a.z,mirror k a.u⟩

theorem mirror_unit (k : Sym) {a : Tile} (ha : a.unit) : (reflected k a).unit :=
  (mirror_dot _ _ _).trans ha

theorem mirror_fits (k : Sym) {a : Tile} {L : ℝ} (ha : a.fits L) :
    (reflected k a).fits L := by
  rw [fits_iff] at *
  fin_cases k <;> simpa [width,reflected,mirror,J] using ha

theorem mirror_inner (k : Sym) {a : Tile} (ha : a.unit) (p : V) :
    (reflected k a).inner p ↔ a.inner (mirror k p) := by
  rw [inner_proj (mirror_unit k ha),inner_proj ha,← max_lt_iff,← max_lt_iff]
  change boxNorm (mirror k a.u) (p - mirror k a.z) < _ ↔
    boxNorm a.u (mirror k p - a.z) < _
  rw [← mirror_box k a.u _,mirror_sub,mirror_mirror]

theorem mirror_score (k : Sym) (a : Tile) (i : Label) :
    score (reflected k a) (perm k i) = score a i := by
  unfold score center reflected
  dsimp only
  rw [mirror_point,← mirror_smul,← mirror_sub,mirror_box]

theorem mirror_owns (k : Sym) {a : Tile} {i : Label} (h : Owns a i) :
    Owns (reflected k a) (perm k i) := by
  constructor
  · rw [mirror_score]
    exact h.1
  · intro j
    rw [mirror_score,← perm_perm k j,mirror_score]
    exact h.2 _

theorem mirror_packing {ι : Type} {f : ι → Tile} {L : ℝ} (k : Sym) (h : Packing L f) :
    Packing L (fun j => reflected k (f j)) := by
  refine ⟨fun j => ⟨mirror_unit k (h.1 j).1,mirror_fits k (h.1 j).2⟩,?_⟩
  intro i j e p x y
  exact h.2 i j e _ ((mirror_inner k (h.1 i).1 p).mp x) ((mirror_inner k (h.1 j).1 p).mp y)

theorem reorient {ι : Type} {f : ι → Tile} {u : ι → V} {L : ℝ} (h : Packing L f)
    (ha : ∀ j, Axis (f j).u (u j)) : Packing L (fun j => withAxis (f j) (u j)) := by
  refine ⟨fun j => ⟨(ha j).norm (h.1 j).1,fits_axis (h.1 j).2 (ha j)⟩,?_⟩
  intro i j e p x y
  exact h.2 i j e _ ((inner_axis (h.1 i).1 (ha i) p).mp x)
    ((inner_axis (h.1 j).1 (ha j) p).mp y)

theorem reorient_owns {a : Tile} {i : Label} {v : V} (h : Owns a i) (hv : Axis a.u v) :
    Owns (withAxis a v) i := by
  simpa only [Owns,score,center,withAxis,axisBox hv] using h

end Sq28.Global
