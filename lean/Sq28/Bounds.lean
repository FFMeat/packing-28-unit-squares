import Sq28.ClipSound
import Sq28.Batch

/-! Bounds F and G for the disjunction of pairwise separating directions.
An owner retains a witness bin for its real pose. Other bins only have to
stay within the checked machine range. -/
namespace Sq28.Discrete

def RulesOK (rs : List Fans) (p : V) : Prop :=
  ∀ r ∈ rs, Valid r ∧ Satisfies r p

structure Represents (z : Zone) (x : Pose) : Prop where
  bin : z.bin = x.bin
  cover : Covers z.shape x.z
  rules : RulesOK z.fixed x.z

structure Fits (zs : Tile) (x : Pose) : Prop where
  sized : ∀ z ∈ zs, Sized z.shape
  witness : ∃ z ∈ zs, Represents z x

theorem Fits.nonempty {zs : Tile} {x : Pose} (h : Fits zs x) : zs ≠ [] := by
  obtain ⟨z,hz,_⟩ := h.witness
  rintro rfl
  simp at hz

structure LineOK (l : Line) : Prop where
  dir : normal l.d = true
  width : ∀ a, Mag 1125899906842624 (l.w a).toInt

structure Bounded (b : Bounds) : Prop where
  free : Mag 18014398509481984 b.free.toInt
  owned : Mag 18014398509481984 b.owned.toInt

theorem min_exact (a b : Int64) : (min a b).toInt = min a.toInt b.toInt := by
  by_cases h : a ≤ b <;> simp [Int64.min_def, min_def, h, ← Int64.le_iff_toInt_le]

theorem minFrom_le (d : P) (n : Int64) (s : Poly) : (minFrom d n s).toInt ≤ n.toInt := by
  induction s generalizing n with
  | nil => exact le_rfl
  | cons a s ih =>
    rw [minFrom]
    exact (ih _).trans (by rw [min_exact]; exact min_le_left _ _)

theorem minFrom_hit (d : P) (n : Int64) {s : Poly} {a : P} (ha : a ∈ s) :
    (minFrom d n s).toInt ≤ (prod d a).toInt := by
  induction s generalizing n with
  | nil => simp at ha
  | cons b s ih =>
    rw [minFrom]
    rcases List.mem_cons.mp ha with rfl|h
    · exact (minFrom_le _ _ _).trans (by rw [min_exact]; exact min_le_right _ _)
    · exact ih _ h

theorem minFrom_low {d : P} {n : Int64} {s : Poly} (hd : normal d = true)
    (hn : -9007199254740992 ≤ n.toInt) (hs : Sized s) :
    -9007199254740992 ≤ (minFrom d n s).toInt := by
  induction s generalizing n with
  | nil => exact hn
  | cons a s ih =>
    rw [minFrom]
    apply ih _ (fun p hp => hs _ (List.mem_cons_of_mem _ hp))
    have ha := hs a (by simp)
    rw [min_exact, prod_exact hd ha]
    exact le_min hn (prod_mag hd ha).1

theorem minDot_projection {d : P} {s : Poly} {p : V} (hd : normal d = true)
    (h : Covers s p) :
    ((minDot d s).toInt : ℝ) ≤ dot (vec d.z) p := by
  obtain ⟨a,ha,hg⟩ := h.support (-vec d.z)
  rw [gain, neg_dot, dot_sub] at hg
  have hm := minFrom_hit d high ha
  rw [prod_exact hd (h.sized _ ha)] at hm
  apply le_trans (Int.cast_le.mpr hm)
  rw [cast_ip]
  exact sub_nonpos.mp (neg_nonneg.mp hg)

def cost (l : Line) (z : Zone) := minDot l.d z.shape + l.w z.bin

theorem cost_data {l : Line} {z : Zone} (hl : LineOK l) (hz : Sized z.shape) :
    (cost l z).toInt = (minDot l.d z.shape).toInt + (l.w z.bin).toInt ∧
    -18014398509481984 ≤ (cost l z).toInt := by
  have lo : -9007199254740992 ≤ (minDot l.d z.shape).toInt :=
    minFrom_low hl.dir (by decide) hz
  have hi : (minDot l.d z.shape).toInt ≤ 18014398509481984 :=
    (minFrom_le _ high _).trans (by decide)
  have hw := hl.width z.bin
  unfold Mag at hw
  rw [cost, Int64.toInt_add, Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)]
  exact ⟨rfl,by omega⟩

theorem gather_bound {l : Line} {z : Zone} {b : Bounds} (hl : LineOK l)
    (hz : Sized z.shape) (hb : Bounded b) : Bounded (gather l b z) := by
  have low := (cost_data hl hz).2
  have h₁ := hb.free
  have h₂ := hb.owned
  unfold cost at low
  unfold Mag at h₁ h₂
  simp only [gather]
  split <;> constructor <;> simp only [Mag,min_exact] <;> omega

theorem bounds_good {l : Line} {zs : Tile} {p : Pose} (hl : LineOK l)
    (hz : Fits zs p) : Bounded (bounds l zs) := by
  have step (t : Tile) (ht : ∀ z ∈ t, Sized z.shape) (b : Bounds) (hb : Bounded b) :
      Bounded (t.foldl (gather l) b) := by
    induction t generalizing b with
    | nil => exact hb
    | cons z t ih =>
      exact ih (fun u hu => ht u (List.mem_cons_of_mem _ hu)) _
        (gather_bound hl (ht z (by simp)) hb)
  exact step zs hz.sized _ (by constructor <;> unfold Mag <;> decide)

def CostBound (b : Bounds) (l : Line) (z : Zone) : Prop :=
  b.free.toInt ≤ (cost l z).toInt ∧
  (l.inc z.bin = true → b.seen = true ∧ b.owned.toInt ≤ (cost l z).toInt)

theorem gather_new (b : Bounds) (l : Line) (z : Zone) : CostBound (gather l b z) l z := by
  cases h : l.inc z.bin <;> simp [CostBound,cost,gather,h,min_exact]

theorem gather_keeps {b : Bounds} {l : Line} {z : Zone} (h : CostBound b l z) (u : Zone) :
    CostBound (gather l b u) l z := by
  unfold CostBound at *
  simp only [gather]
  split <;> simp only [min_exact] <;> refine ⟨(min_le_left _ _).trans h.1,?_⟩
  · intro hz
    exact ⟨trivial, (min_le_left _ _).trans (h.2 hz).2⟩
  · exact h.2

theorem bounds_hit (l : Line) {zs : Tile} {z : Zone} (hz : z ∈ zs) :
    CostBound (bounds l zs) l z := by
  have step (t : Tile) (b : Bounds) (h : CostBound b l z ∨ z ∈ t) :
      CostBound (t.foldl (gather l) b) l z := by
    induction t generalizing b with
    | nil => exact h.resolve_right (by simp)
    | cons u t ih =>
      apply ih
      rcases h with h|h
      · exact Or.inl (gather_keeps h u)
      rcases List.mem_cons.mp h with rfl|h
      · exact Or.inl (gather_new _ _ _)
      · exact Or.inr h
  exact step zs _ (.inr hz)

theorem projected {l : Line} {zs : Tile} {p : Pose} (hl : LineOK l) (hz : Fits zs p) :
    let b := bounds l zs
    let v := dot (vec l.d.z) p.z + (l.w p.bin).toInt
    (b.free.toInt : ℝ) ≤ v ∧ (l.inc p.bin = true → b.seen = true ∧ (b.owned.toInt : ℝ) ≤ v) := by
  obtain ⟨z,hmem,hpose⟩ := hz.witness
  obtain ⟨h₁,h₂⟩ := bounds_hit l hmem
  have cost_le : ((cost l z).toInt : ℝ) ≤ dot (vec l.d.z) p.z + (l.w p.bin).toInt := by
    rw [(cost_data hl hpose.cover.sized).1, Int.cast_add, hpose.bin]
    exact add_le_add_left (minDot_projection hl.dir hpose.cover) _
  rw [hpose.bin] at h₂
  exact ⟨(Int.cast_le.mpr h₁).trans cost_le, fun h =>
    ⟨(h₂ h).1, (Int.cast_le.mpr (h₂ h).2).trans cost_le⟩⟩

end Sq28.Discrete
