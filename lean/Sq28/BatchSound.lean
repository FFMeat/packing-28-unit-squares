import Sq28.SearchSound
import Sq28.Routes

/-! The exact logical implications discharged by the finite evaluations.
All incidence, width and input conversions are covered by these statements. -/
namespace Sq28.Discrete

theorem border_holds {m : Z2} {p : V} (h : (around m 1750004).Has p) :
    ∀ v ∈ border m, v.Holds p := by
  intro v hv
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hv
  simp only [Box.Has,around,Int.cast_add,Int.cast_sub,Int.cast_ofNat] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl <;> simp [Plane.Holds,ip,vec,dot] <;> linarith

theorem keep_border {v : Tile} {r : Rule} {x : Pose} (hv : Fits v x)
    (hr : ∀ h ∈ r, h.Holds x.z) :
    Fits (r.foldl (fun zs h => intersectTile zs h 0) v) x := by
  induction r generalizing v with
  | nil => exact hv
  | cons h r ih =>
    exact ih (intersect_fits 0 hv (hr h (by simp))) (fun k hk => hr k (List.mem_cons_of_mem _ hk))

theorem restricted_start {g : Grid} {A : Active} {ref : Marks} {p : Label → Pose}
    (hg : Ready g) (hp : Realized g marks A p) (hx : InBoxes ref A p 1750004) :
    RealBoard A p (restricted (table (source g)) A ref) := by
  intro i hi
  simp only [readAt,restricted,Array.getElem?_ofFn,dite_eq_left i.isLt,Fin.eta,hi,
    ite_true,Option.getD_some,owner]
  exact keep_border (initial_fits hg (hp.1 i hi)) (border_holds (hx i hi))

theorem refine_sound {g : Grid} {A up : Active} {ref : Marks} (hg : Ready g)
    (h : refineCheck (table (source g)) A up ref = true) : Refined g marks ref A up := by
  intro p hp hx
  have hv := propagation hg hp (ids A) (restricted_start hg hp hx) 100
  unfold refineCheck at h
  cases he : propagate (table (source g)) A (ids A) (restricted (table (source g)) A ref) 100 with
  | none => rw [he] at hv; exact False.elim hv
  | some u =>
    rw [he] at hv h
    obtain ⟨hb,ha⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨confined_sound hv hb,angles_sound hv ha⟩

theorem bridge_sound (h : bridgeTest = true) : BridgeResult := by
  obtain ⟨hi,hc⟩ := (Bool.and_eq_true_iff (x := inputOK (source bridge))
    (y := refineCheck (table (source bridge)) refMask upright refPos)).mp h
  exact refine_sound (g := bridge) ⟨by decide,hi⟩ hc

theorem route_mem (k : Route) : k.grid ∈ mainGrids := by
  cases k <;> simp only [Route.grid,mainGrids,List.mem_cons,List.not_mem_nil] <;> tauto

theorem scale_ne (k : Route) : k.grid.q ≠ 0 := by cases k <;> decide

theorem batch_sound {k : Route} {ms : Array ℕ} (h : runRoute k ms = true)
    {m : ℕ} (hm : m ∈ ms) (hk : selectRoute m = k) : Result m := by
  obtain ⟨hi,ht⟩ := Bool.and_eq_true_iff.mp h
  have hw := Array.all_eq_true_iff_forall_mem.mp ht m
    (Array.mem_filter.mpr ⟨hm,decide_eq_true hk⟩)
  exact ⟨k.grid,route_mem k,classify_sound ⟨scale_ne k,hi⟩ hw⟩

theorem in_band {m : ℕ} (hm : m ∈ canonicalMasks) :
    ∃ b ∈ bands, m ∈ b.toArray.flatten := by
  rw [canonicalMasks,← bands_all] at hm
  obtain ⟨s,hs,hms⟩ := Array.mem_flatten.mp hm
  obtain ⟨b,hb,hsb⟩ := List.mem_flatten.mp (List.mem_toArray.mp hs)
  exact ⟨b,hb,Array.mem_flatten.mpr ⟨s,List.mem_toArray.mpr hsb,hms⟩⟩

theorem of_batches
    (hc : ∀ b ∈ bands, runRoute .coarse b.toArray.flatten = true)
    (hx : ∀ k, k ≠ .coarse → runRoute k canonicalMasks = true) :
    ∀ m ∈ canonicalMasks, Result m := by
  intro m hm
  by_cases hk : selectRoute m = .coarse
  · obtain ⟨b,hb,hm'⟩ := in_band hm
    exact batch_sound (hc b hb) hm' hk
  · exact batch_sound (hx (selectRoute m) hk) hm rfl

end Sq28.Discrete
