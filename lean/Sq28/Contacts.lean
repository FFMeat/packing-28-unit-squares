import Sq28.Directions

/-! A contact witness is accepted only after geometric checks against the
algebraic design. Its vertex is drawn from a finite list of real points. -/
namespace Sq28
open Design
abbrev TileId := Fin 28

structure Contact where
  i : TileId
  j : Option TileId
  n : Dir
  k : TileId
  r : Fin 4
  deriving Repr

namespace Contact

def point (v : Contact) := (ref v.k).corner v.r

def gapForm (p q : Design) (d : Dir) :=
  d.proj q - d.proj p - d.extent p - d.extent q

def slack (p q : Design) (n m : Dir) : Bool :=
  decide (m = n) || (Lin.const (-1) - (5:ℤ) • gapForm p q m).ok

def gapTest (p q : Design) (n : Dir) : Bool :=
  (Dir.owners p ++ Dir.owners q).all (slack p q n)

def wallTest (x : Design) (n : Dir) : Bool :=
  n.straight && decide (n.proj x = Lin.length)

def pairTest (v : Contact) (j : TileId) : Bool :=
  decide (v.i ≠ j) && v.point.member (ref j) && gapTest (ref v.i) (ref j) v.n

def checked (v : Contact) : Bool :=
  v.point.member (ref v.i) &&
    match v.j with
    | none => wallTest v.point v.n
    | some j => pairTest v j

theorem point_ok (v : Contact) : v.point.coherent := Design.corner_ok (ref_ok _) _

theorem slack_ok {p q : Design} {n m : Dir} (hp : p.coherent) (hq : q.coherent)
    (h : slack p q n m = true) :
    m.vec = n.vec ∨
      dot m.vec (q.tile.z-p.tile.z) - width p.tile.u m.vec - width q.tile.u m.vec ≤ -1/10 := by
  rcases Bool.or_eq_true_iff.mp h with h|h
  · exact Or.inl (congrArg Dir.vec (of_decide_eq_true h))
  · right
    have ht := Lin.sound h
    simp only [gapForm,Lin.val_sub,Lin.val_const,Lin.val_zsmul,Dir.extent_ok,
      Dir.projection hp,Dir.projection hq,Int.cast_neg,Int.cast_one] at ht
    norm_num at ht
    rw [dot_sub]
    linarith only [ht]

theorem gap_ok {p q : Design} {n : Dir} (hp : p.coherent) (hq : q.coherent)
    (h : gapTest p q n = true) : GapOK p.tile q.tile n.vec := by
  intro m hm
  obtain ⟨d,hd,rfl⟩ : ∃ d ∈ Dir.owners p ++ Dir.owners q, d.vec = m := by
    rcases hm with hm|hm
    · obtain ⟨d,hd,he⟩ := Dir.covers hm
      exact ⟨d,List.mem_append_left _ hd,he⟩
    · obtain ⟨d,hd,he⟩ := Dir.covers hm
      exact ⟨d,List.mem_append_right _ hd,he⟩
  exact slack_ok hp hq (List.all_eq_true.mp h d hd)

theorem wall_ok {x : Design} {n : Dir} (hx : x.coherent) (h : wallTest x n = true) :
    Axis ex n.vec ∧ dot n.vec x.tile.z = side t/2 := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  have hw := congrArg Lin.val (of_decide_eq_true h₂ : n.proj x = Lin.length)
  rw [Dir.projection hx,Lin.val_length] at hw
  exact ⟨Dir.straight_axis h₁,by linarith only [hw]⟩

def cost (v : Contact) : ℤ := if v.j.isSome then 125 else 9

noncomputable def value (v : Contact) (F : TileId → Tile) : ℝ :=
  let z (i) := linPt (reference i) (F i) v.point.tile.z v.n.vec
  match v.j with
  | none => -z v.i
  | some j => z j - z v.i

def wall (v : Contact) : ℤ := if v.j.isSome then 0 else 1

theorem row_at {L : ℝ} {v : Contact} (hc : v.checked = true)
    {h : ℝ} {F : TileId → Tile} (hf : Packing L F)
    (hclose : ∀ i, Close h (reference i) (F i)) :
    -((v.cost:ℝ)/25*h^2) - (v.wall:ℝ)*(L-side t)/2 ≤ v.value F := by
  obtain ⟨hm,hh⟩ := Bool.and_eq_true_iff.mp hc
  have hp : (reference v.i).closed v.point.tile.z :=
    Design.member_ok v.point_ok (ref_ok _) hm
  cases he : v.j with
  | none =>
    rw [he] at hh
    obtain ⟨hn,hw⟩ := wall_ok v.point_ok hh
    simpa [cost,wall,he,value] using (hclose v.i).wall_row_at hp hn hw (hf.1 v.i).2
  | some j =>
    rw [he] at hh
    change pairTest v j = true at hh
    simp only [pairTest,Bool.and_eq_true,decide_eq_true_eq] at hh
    have hq : (reference j).closed v.point.tile.z :=
      Design.member_ok v.point_ok (ref_ok _) hh.1.2
    have hg := gap_ok (ref_ok _) (ref_ok _) hh.2
    have result := (hclose v.i).pair_row (hclose j) hp hq hg (hf.2 v.i j hh.1.1)
    norm_num [cost,wall,he,value]
    linarith only [result]

theorem row {v : Contact} (hc : v.checked = true)
    {h : ℝ} {F : TileId → Tile} (hf : Packing (side t) F)
    (hclose : ∀ i, Close h (reference i) (F i)) :
    -((v.cost:ℝ)/25*h^2) ≤ v.value F := by
  simpa using row_at hc hf hclose

end Contact
end Sq28
