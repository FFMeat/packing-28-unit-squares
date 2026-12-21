import Sq28.Global.Framing
import Sq28.Global.Blocks

/-! The checked cover for arbitrary tile angles. -/

noncomputable section
namespace Sq28.Global

def Ownable (a : Tile) (p : Z2) : Prop := InBox a.u (center a - vec p) 1998000

theorem from_frame {c d e w : ℤ} {q : Frame} (hs : Sound c d e w q) (z : V) (p : Z2)
    (h : q.hit (c*z.1 + d*z.2) (c*z.2 - d*z.1) (transform c d p)) :
    InBox (mdir c d e) (z - vec p) ((q.r:ℝ)/e) := by
  have he := hs.he
  simp only [Frame.hit,transform] at h
  push_cast at h
  have a : (e:ℝ) * dot (mdir c d e) (z - vec p) =
      c*z.1 + d*z.2 - ((c:ℝ)*p.1+(d:ℝ)*p.2) := by
    simp only [dot, mdir,vec,Prod.fst_sub,Prod.snd_sub]
    field_simp
    ring
  have b : (e:ℝ) * dot (J (mdir c d e)) (z - vec p) =
      c*z.2 - d*z.1 - ((c:ℝ)*p.2-(d:ℝ)*p.1) := by
    simp only [dot, J,mdir,vec,Prod.fst_sub,Prod.snd_sub]
    field_simp
    ring
  rw [← a, ← b, abs_mul, abs_mul, abs_of_pos he] at h
  simp only [InBox, le_div_iff₀ he]
  simpa only [mul_comm (e:ℝ)] using h

theorem cell_to_tile {c d e w : ℤ} {q : Frame} (hs : Sound c d e w q)
    (norm : c^2 + d^2 = e^2) (unit : dot (mdir c d e) (mdir c d e) = 1)
    (test : q.check (marks.map (transform c d)) = true)
    {a : Tile} {L : ℝ} (hu : a.unit) (fit : a.fits L) (hf : first a.u)
    (hL : L ≤ board) (hw : 0 ≤ (w:ℝ) / 2048)
    (close : dot (a.u - mdir c d e) (a.u - mdir c d e) ≤ ((w:ℝ) / 2048)^2) :
    ∃ p ∈ marks, Ownable a p := by
  obtain ⟨hx,hy⟩ := wall_box fit hf hL
  have x := hs.wall_cap hu hf hw close hx
  have y := hs.wall_cap hu hf hw close hy
  have inside := hs.enters norm _ _ x y
  obtain ⟨p',hp',hit⟩ := Frame.check_sound inside _ test
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hp'
  have result := change_frame hu unit hw close (from_frame hs (center a) p hit)
  have shrink : (1+(w:ℝ)/2048)*((q.r:ℝ)/e) ≤ 1998000 := by
    have he := hs.he
    field_simp
    linarith only [hs.scale]
  exact ⟨p,hp,result.1.trans shrink,result.2.trans shrink⟩

theorem cover_first {a : Tile} {L : ℝ} (hu : a.unit) (fit : a.fits L) (hf : first a.u)
    (hL : L ≤ board) : ∃ p ∈ marks, Ownable a p := by
  obtain ⟨x,hx,hx',ux⟩ := first_param hu hf
  obtain ⟨l,z,hl,hz,h⟩ := tangent_cover (2048*x) (by simpa using hx) (by norm_num; linarith)
  obtain ⟨_,lt,_⟩ := cell_edges h
  simp only [runCell,Bool.and_eq_true] at h
  obtain ⟨⟨_,cert⟩,test⟩ := h
  have frame_eq := cde_dir (l+z)
  apply cell_to_tile (to_sound cert) (cde_norm _) (by rw [frame_eq,dir_unit]) test hu fit hf hL
  · exact div_nonneg (by exact_mod_cast sub_nonneg.mpr lt.le) (by norm_num)
  · rw [ux,frame_eq]
    apply chord_bound
    push_cast
    rw [abs_le]
    constructor <;> linarith

end Sq28.Global
