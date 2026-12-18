import LaneB.RecordSites
import LaneB.ExtendTests
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}

variable {W : Alg e} {C ε η : ℝ} {s : Finset (Torus L)}

def rowBase (g : Mesh L n h) (f : TwoD.J.Frame e n) (s : Finset (Torus L)) (b : Bool)
    (i : Torus n) := keep (doubled e) (viewSites g s b) (drawn e b s (f.patch i))

def rowLost (g : Mesh L n h) (f : TwoD.J.Frame e n) (s : Finset (Torus L)) (i : Torus n) :=
  keep (doubled e) (viewSites g s true) (rowBase g f s false i)

theorem drawn_pad (b : Bool) (s : Finset (Torus L)) (T : Alg e) :
    drawn e b s T = (Fintype.card (Config e) : ℝ) • padded b s T := by
  let _ := config_ne e
  have h : (Fintype.card (Config e) : ℝ) ≠ 0 := by positivity
  rw [padded,smul_smul,mul_inv_cancel₀ h,one_smul]

theorem common_drawn {X : Alg e} (hx : X.IsHermitian) (s : Finset (Torus L)) (b : Bool) :
    keep (doubled e) (chosen false s sᶜ) (drawn e b s X) =
    keep (doubled e) (chosen false s sᶜ) (drawn e false s X) := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  refine zero_shadow ((drawn_herm hx _ _).sub (drawn_herm hx _ _)) ?_
  intro T hT
  obtain ⟨Z,hz,rfl⟩ := chosen_exists hT
  have h : drawn e false s Z = drawn e b s Z :=
    (drawn_fixed hz false).trans (drawn_fixed hz b).symm
  rw [quad_sub,drawn_pad b s X,drawn_pad false s X,quad_scale,quad_scale,quad_padded,h,
    quad_padded,sub_self]

theorem row_lost (he : Exterior g W f C) (s : Finset (Torus L)) (b : Bool) (i : Torus n) :
    keep (doubled e) (viewSites g s (!b)) (rowBase g f s b i) = rowLost g f s i := by
  change _ = keep _ (viewSites g s (!false)) (rowBase g f s false i)
  rw [rowBase,rowBase,keep_inter,keep_inter,common_sites,common_sites]
  exact common_drawn (he.positive i).isHermitian s b

theorem patch_draw (he : Exterior g W f C) {I : Finset (Torus n)} {i : Torus n}
    (hi : i ∈ I) (b : Bool) :
    drawn e b (holes g I) (f.patch i) = drawn e b (vertex g i) (f.patch i) :=
  drawn_congr (fun x hx => by simp [route,local_region he hi hx]) (he.locality i)

theorem patch_draw_support (he : Exterior g W f C) {I : Finset (Torus n)} {i : Torus n}
    (hi : i ∈ I) (b : Bool) :
    Supported (doubled e) (outputSites g f i) (drawn e b (holes g I) (f.patch i)) := by
  rw [patch_draw he hi]
  exact supported_mono (chosen_local _ _ _ _) (drawn_support (he.locality i) _ _)

theorem row_close (he : Exterior g W f C) {I : Finset (Torus n)} {i : Torus n} (hi : i ∈ I)
    {b : Bool} {A : Alg (doubled e)} (ha : Protects g f i b ε η A) (c : Bool) :
    Close (if c = b then ε else η)
      (keep (doubled e) (viewSites g (holes g I) c) ((Fintype.card (Config e) : ℝ) • A))
      (rowBase g f (holes g I) c i) := by
  have hs := patch_draw_support he hi c
  rw [rowBase,map_smul,view_local he hi c ha.2.1,view_local he hi c hs,patch_draw he hi,
    drawn_pad,map_smul]
  exact close_scale (Nat.cast_nonneg _)
    (drawn_close (he.positive i).isHermitian ha.1.isHermitian (ha.2.2 c))


end TwoD.B
