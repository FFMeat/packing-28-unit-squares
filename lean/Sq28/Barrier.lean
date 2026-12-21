import Sq28.Lines

/-! One broadcast. Each real separating ray contributes a usable
alternative, possibly via the cone reductions of the plane stack. -/
namespace Sq28.Discrete

theorem sum_data {l : Line} {u : Int64} (hl : LineOK l)
    (hu : Mag 18014398509481984 u.toInt) (a : ℕ) :
    (u+l.w a).toInt = u.toInt + (l.w a).toInt ∧
      Mag 36028797018963968 (u+l.w a).toInt := by
  have hm := hu.add (hl.width a)
  rw [Int64.toInt_add, hm.exact (by decide)]
  exact ⟨rfl,hm.weaken (by decide)⟩

theorem solid_sum {l : Line} {u : Int64} (hl : Usable l)
    (hu : Mag 18014398509481984 u.toInt) (a : ℕ) :
    Solid ⟨l.d,u+l.w a⟩ := by
  refine ⟨(good_spec _).mpr ⟨hl.1.dir,?_⟩,hl.2⟩
  exact (sum_data hl.1 hu a).2

def Offers (e : Line × Bounds) (a : ℕ) (p : V) : Prop :=
  if e.1.inc a then
    (Wall.mk e.1.d (e.2.free + e.1.w a)).plane.Holds p
  else e.2.seen = true ∧ (Wall.mk e.1.d (e.2.owned + e.1.w a)).plane.Holds p

def UsablePair (e : Line × Bounds) := Usable e.1 ∧ Bounded e.2

theorem emit_sound (a : ℕ) {r : Fans} {e : Line × Bounds} (hr : Strong r)
    (he : UsablePair e) :
    Strong (emit a r e) ∧ ∀ p, Satisfies r p ∨ Offers e a p → Satisfies (emit a r e) p := by
  cases h : e.1.inc a with
  | false =>
    cases k : e.2.seen with
    | false => simp [emit,Offers,h,k,hr]
    | true =>
      obtain ⟨hs,hp⟩ := push_sound (solid_sum he.1 he.2.owned a) hr
      simp only [Offers,emit,h,k,Bool.false_eq_true,ite_false,ite_true,true_and]
      exact ⟨hs,fun p v => hp p (sat_cons.mpr v.symm)⟩
  | true =>
    obtain ⟨hs,hp⟩ := push_sound (solid_sum he.1 he.2.free a) hr
    simp only [Offers,emit,h,ite_true]
    exact ⟨hs,fun p v => hp p (sat_cons.mpr v.symm)⟩

theorem exits_sound {b : Barrier} (hb : ∀ e ∈ b, UsablePair e) (a : ℕ) :
    Strong (exits b a) ∧ ∀ p, (∃ e ∈ b, Offers e a p) → Satisfies (exits b a) p := by
  have loop (t : Barrier) (ht : ∀ e ∈ t, UsablePair e) (r : Fans) (hr : Strong r) :
      Strong (t.foldl (emit a) r) ∧
      ∀ p, Satisfies r p ∨ (∃ e ∈ t, Offers e a p) → Satisfies (t.foldl (emit a) r) p := by
    induction t generalizing r with
    | nil => simp [hr]
    | cons e t ih =>
      obtain ⟨hu,hv⟩ := emit_sound a hr (ht e (by simp))
      obtain ⟨hs,hp⟩ := ih (fun e he => ht e (List.mem_cons_of_mem _ he)) _ hu
      refine ⟨hs,?_⟩
      intro p h
      apply hp
      rcases h with h|⟨v,hm,hv'⟩
      · exact .inl (hv p (.inl h))
      · rcases List.mem_cons.mp hm with rfl|h
        · exact .inl (hv p (.inr hv'))
        · exact .inr ⟨v,h,hv'⟩
  obtain ⟨h,k⟩ := loop b hb [] (by simp [Strong])
  exact ⟨h,fun p hp => k p (.inr hp)⟩

theorem wall_separation {l : Line} {x y : Pose} {u : Int64} (hl : LineOK l)
    (hu : Mag 18014398509481984 u.toInt)
    (hp : (((l.w x.bin).toInt + (l.w y.bin).toInt : ℤ) : ℝ) ≤ dot (vec l.d.z) (x.z-y.z))
    (hb : (u.toInt:ℝ) ≤ dot (vec l.d.z) y.z + (l.w y.bin).toInt) :
    (Wall.mk l.d (u + l.w x.bin)).plane.Holds x.z := by
  change ((u+l.w x.bin).toInt:ℝ) ≤ dot (vec l.d.z) x.z
  rw [(sum_data hl hu x.bin).1, Int.cast_add]
  rw [Int.cast_add, dot_sub] at hp
  linarith only [hp,hb]

theorem separation_offer {l : Line} {t : Tile} {x y : Pose}
    (hl : LineOK l) (hy : Fits t y)
    (hc : l.inc x.bin = true ∨ l.inc y.bin = true)
    (hp : (((l.w x.bin).toInt + (l.w y.bin).toInt : ℤ) : ℝ) ≤ dot (vec l.d.z) (x.z-y.z)) :
    Offers (l,bounds l t) x.bin x.z := by
  obtain ⟨h₁,h₂⟩ := projected hl hy
  have hb := bounds_good hl hy
  simp only [Offers]
  split
  · exact wall_separation hl hb.free hp h₁
  · rename_i hx
    obtain ⟨hseen,hb'⟩ := h₂ (hc.resolve_left hx)
    exact ⟨hseen,wall_separation hl hb.owned hp hb'⟩

theorem barrier_good {g : Grid} {t : Tile} {y : Pose} (hg : Ready g) (hy : Fits t y) :
    ∀ e ∈ barrier (linesFor (source g)) t, UsablePair e := by
  intro e he
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp he
  have hu := lines_usable hg _ hl
  exact ⟨hu,bounds_good hu.1 hy⟩

theorem cap_sound {g : Grid} {t : Tile} {x y : Pose} (hg : Ready g) (hy : Fits t y)
    (ha : x.bin < g.K) (hb : y.bin < g.K) (hp : Pair g x y) :
    let r := (cap g.K (linesFor (source g)) t)[x.bin]?.getD []
    Valid r ∧ Satisfies r x.z := by
  obtain ⟨j,hj,hc,hp⟩ := hp
  simp only [cap,Array.getElem?_ofFn,dite_eq_left ha,Option.getD_some]
  obtain ⟨h₁,h₂⟩ := exits_sound (barrier_good hg hy) x.bin
  refine ⟨h₁.valid,h₂ _ ?_⟩
  let l := lineFor (source g) j
  have hm : l ∈ linesFor (source g) :=
    List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩
  refine ⟨(l,bounds l t),List.mem_map.mpr ⟨l,hm,rfl⟩,
    separation_offer (x := x) (line_usable hg hj).1 hy ?_ ?_⟩
  · rw [line_inc j ha,line_inc j hb]
    exact hc
  · rw [line_width hg hj ha,line_width hg hj hb,line_dir hg hj]
    exact hp

end Sq28.Discrete
