import Sq28.Global.Return

/-! Canonical axes, nearest marks and the injective assignment.
A nearest mark does not have to be unique. -/
noncomputable section
namespace Sq28.Global

def boxNorm (u x : V) := max |dot u x| |dot (J u) x|

theorem inBox_iff {u x : V} {r : ℝ} : InBox u x r ↔ boxNorm u x ≤ r :=
  max_le_iff.symm

theorem axisBox {u v : V} (h : Axis u v) (x : V) : boxNorm v x = boxNorm u x := by
  rcases h with rfl|rfl|rfl|rfl <;> simp [boxNorm,max_comm]

theorem first_axis (u : V) : ∃ v, Axis u v ∧ first v := by
  rcases le_total 0 u.1 with ha | ha <;> rcases le_total 0 u.2 with hb | hb
  · exact ⟨u,.inl rfl,ha,hb⟩
  · exact ⟨J u,.inr (.inr (.inl rfl)),neg_nonneg.mpr hb,ha⟩
  · exact ⟨-J u,.inr (.inr (.inr rfl)),by simpa [J] using hb,neg_nonneg.mpr ha⟩
  · exact ⟨-u,.inr (.inl rfl),neg_nonneg.mpr ha,neg_nonneg.mpr hb⟩

def withAxis (a : Tile) (v : V) : Tile := ⟨a.z,v⟩

theorem fits_axis {a : Tile} {v : V} {L : ℝ} (fit : a.fits L) (h : Axis a.u v) :
    (withAxis a v).fits L := by
  have widths (n : V) : width v n = width a.u n := by
    rcases h with rfl|rfl|rfl|rfl <;> simp [width,J_neg,J_J,dot_neg,add_comm]
  rw [fits_iff]
  simp only [withAxis,widths]
  exact fits_iff.mp fit

theorem inner_axis {a : Tile} {v : V} (ha : a.unit) (h : Axis a.u v) (x : V) :
    (withAxis a v).inner x ↔ a.inner x := by
  rw [inner_proj (a:=withAxis a v) (h.norm ha),inner_proj ha]
  change (|dot v (x-a.z)| < 1/2 ∧ |dot (J v) (x-a.z)| < 1/2) ↔ _
  rw [← max_lt_iff,← max_lt_iff]
  change boxNorm v _ < _ ↔ boxNorm a.u _ < _
  rw [axisBox h]

theorem cover {a : Tile} {L : ℝ} (ha : a.unit) (fit : a.fits L) (hL : L ≤ board) :
    ∃ p ∈ marks, Ownable a p := by
  obtain ⟨v,hv,hf⟩ := first_axis a.u
  obtain ⟨p,hp,ok⟩ := cover_first (a:=withAxis a v) (hv.norm ha) (fits_axis fit hv) hf hL
  refine ⟨p,hp, inBox_iff.mpr ?_⟩
  rw [← axisBox hv]
  exact inBox_iff.mp ok

abbrev Label := Fin 32

def point (i : Label) : Z2 := marks.get ⟨i.val, i.isLt⟩

def score (a : Tile) (i : Label) : ℝ := boxNorm a.u (center a - vec (point i))

def Owns (a : Tile) (i : Label) : Prop :=
  score a i ≤ 1998000 ∧ ∀ j : Label, score a i ≤ score a j

theorem assign {a : Tile} {L : ℝ} (ha : a.unit) (fit : a.fits L) (hL : L ≤ board) :
    ∃ i : Label, Owns a i := by
  obtain ⟨p,hp,ok⟩ := cover ha fit hL
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hp
  obtain ⟨i,hi⟩ := Finite.exists_min (score a)
  exact ⟨i, (hi ⟨j.val,j.isLt⟩).trans (inBox_iff.mp ok),hi⟩

def physical (i : Label) : V := ((1:ℝ) / 4000000) • vec (point i)

theorem own_inner {a : Tile} {i : Label} (ha : a.unit) (h : score a i ≤ 1998000) :
    a.inner (physical i) := by
  rw [inner_proj ha]
  obtain ⟨x,y⟩ := inBox_iff.mpr h
  have aux (v : V) (e : |dot v (center a - vec (point i))| ≤ 1998000) :
      |dot v (physical i - a.z)| < 1/2 := by
    rw [center,dot_sub,dot_smul,abs_le] at e
    rw [physical,dot_sub,dot_smul,abs_lt]
    constructor <;> linarith only [e.1,e.2]
  exact ⟨aux _ x,aux _ y⟩

def Assigned {ι : Type} (f : ι → Tile) (lab : ι → Label) : Prop :=
  ∀ i, Owns (f i) (lab i)

theorem injection {ι : Type} {f : ι → Tile} {L : ℝ}
    (h : Packing L f) {lab : ι → Label} (a : Assigned f lab) : Function.Injective lab := by
  intro i j e
  by_contra hn
  have ii := own_inner (h.1 i).1 (a i).1
  have jj := own_inner (h.1 j).1 (a j).1
  rw [e] at ii
  exact h.2 i j hn _ ii jj

theorem label_all {ι : Type} {f : ι → Tile} {L : ℝ} (h : Packing L f) (hL : L ≤ board) :
    ∃ lab : ι ↪ Label, Assigned f lab := by
  have ex : ∀ i, ∃ j : Label, Owns (f i) j :=
    fun i => assign (h.1 i).1 (h.1 i).2 hL
  choose lab hs using ex
  exact ⟨⟨lab,injection h hs⟩,hs⟩

end Sq28.Global
