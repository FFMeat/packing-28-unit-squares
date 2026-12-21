import Sq28.StaticSound

/-! Cutting one tile preserves its witness bin. The statement covers
static re-clipping after a broadcast and both branches of a split. -/
namespace Sq28.Discrete

def changedZone (r : ℕ → Fans) (n : ℕ) (z : Zone) : Tile :=
  match clip z.shape (r z.bin) with
  | none => [z]
  | some q =>
    let s := if q.isEmpty then [] else staticClip z.fixed q n
    if s.isEmpty then [] else [{z with shape := s}]

def cutOutput (r : ℕ → Fans) (n : ℕ) (t : Tile) := (cutTile r n t).getD t

theorem cut_cons (r : ℕ → Fans) (n : ℕ) (z : Zone) (t : Tile) :
    cutOutput r n (z::t) = changedZone r n z ++ cutOutput r n t := by
  unfold cutOutput changedZone
  rw [cutTile]
  cases h : clip z.shape (r z.bin) with
  | none => cases cutTile r n t <;> rfl
  | some q =>
    dsimp only
    split <;> simp_all
    split <;> rfl

theorem cut_output (r : ℕ → Fans) (n : ℕ) (t : Tile) :
    cutOutput r n t = t.flatMap (changedZone r n) := by
  induction t with
  | nil => rfl
  | cons z t ih => rw [cut_cons,ih,List.flatMap_cons]

theorem changed_sized (r : ℕ → Fans) (n : ℕ) {z : Zone} (h : Sized z.shape) :
    ∀ v ∈ changedZone r n z, Sized v.shape := by
  intro v hv
  unfold changedZone at hv
  cases hc : clip z.shape (r z.bin) with
  | none =>
    rw [hc] at hv
    have : v = z := List.mem_singleton.mp hv
    exact this.symm ▸ h
  | some q =>
    rw [hc] at hv
    have hq := clip_sized hc
    cases q with
    | nil => simp at hv
    | cons a q =>
      simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false] at hv
      split at hv
      · simp at hv
      · rw [List.mem_singleton.mp hv]
        exact static_sized _ hq n

theorem changed_represents {r : ℕ → Fans} (n : ℕ) {z : Zone} {x : Pose}
    (h : Represents z x) (hr : Valid (r x.bin)) (hp : Satisfies (r x.bin) x.z) :
    ∃ v ∈ changedZone r n z, Represents v x := by
  unfold changedZone
  rw [h.bin]
  cases hc : clip z.shape (r x.bin) with
  | none => exact ⟨z,by simp,h⟩
  | some q =>
    have hq := clip_covers h.cover hr hp hc
    have hu := static_covers h.rules hq n
    simp only [List.isEmpty_iff, hq.nonempty, hu.nonempty, ite_false, List.mem_singleton]
    exact ⟨_,rfl,rfl,hu,h.rules⟩

theorem cut_fits {t : Tile} {r : ℕ → Fans} {x : Pose} (n : ℕ)
    (h : Fits t x) (hr : Valid (r x.bin)) (hp : Satisfies (r x.bin) x.z) :
    Fits (cutOutput r n t) x := by
  rw [cut_output]
  constructor
  · intro v hv
    obtain ⟨z,hz,hv⟩ := List.mem_flatMap.mp hv
    exact changed_sized r n (h.sized _ hz) _ hv
  · obtain ⟨z,hz,hv⟩ := h.witness
    obtain ⟨u,hu,hu'⟩ := changed_represents n hv hr hp
    exact ⟨u,List.mem_flatMap.mpr ⟨z,hz,hu⟩,hu'⟩

theorem intersect_fits {t : Tile} {h : Plane} {x : Pose} (n : ℕ)
    (ht : Fits t x) (hp : h.Holds x.z) : Fits (intersectTile t h n) x := by
  rw [intersectTile]
  split
  · rename_i hc
    have h₁ : [h].all planeOK = true := by simp [hc]
    obtain ⟨hv,hs⟩ := packed_ok h₁ (show Hits [h] x.z from ⟨h,by simp,hp⟩)
    exact cut_fits (r := fun _ => [packPlane h]) n ht hv hs
  · exact ht

end Sq28.Discrete
