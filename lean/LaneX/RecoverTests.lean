import LaneX.Raw
import LaneX.ProtectedViews

noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.X
open TwoD.B
open TwoD.J (Mesh Slots doubled drawn route layers original)

set_option linter.unusedSectionVars false

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {F : Interaction e}
variable {d₀ z m : ℕ} {r J β C c A B H Q q : ℝ} {t : PerRates}

set_option maxHeartbeats 480000


open TwoD.J (quad rotation vertex retained)
variable {Z Y v : Finset (Torus L)} {P : Alg (doubled e)} {A G W U T : Alg e}
variable {i : Torus n} {f : TwoD.J.Frame e n} {b : Bool}

theorem quad_action (X V T : Op ι) : quad (amp V X) T = quad X (T*V) := by
  rw [quad_amp,quad_amp,compose_amp]

theorem quad_unitary {V T : Op ι} (hv : rotation V) (hc : Commute T V) (X : Op ι) :
    quad X (T*V) = quad X T := by
  rw [hc.eq,quad,conjTranspose_mul,mul_assoc,← mul_assoc Vᴴ,hv.2,one_mul,quad]

theorem wire_rotation (v : Finset (Torus L)) (hu : rotation U) :
    rotation (wire e v U) := by
  rw [rotation,← wire_star,← map_mul,← map_mul,hu.1,hu.2,map_one]
  exact ⟨rfl,rfl⟩

theorem old_weight (he : Exposed g f i b Z Y G W A U P) (T : Alg e) :
    quad (amp G W) T = quad (inverseDim e • P) (wire e (sector g i (!b)) (T*U)) := by
  let a := sector g i (!b)
  have ht : quad (inverseDim e • wire e a (amp G W)) (wire e a T) = quad (amp G W) T :=
    quad_padded true a (amp G W) T
  have hq : quad (keep (doubled e) (ports a Finset.univ) P) (wire e a (T*U)) =
      quad P (wire e a (T*U)) := shadow_quad P (wire_univ ..)
  rw [← ht,quad_scale,← he.old,quad_action,← map_mul,hq,quad_scale]

theorem face_weight (he : Exposed g f i b Z Y G W A U P) (T : Alg e) :
    quad (inverseDim e • P) (vis e T) = quad A T := by
  have ht : quad (inverseDim e • vis e A) (vis e T) = quad A T := quad_padded true ∅ A T
  have hq : quad (keep (doubled e) (face L) P) (vis e T) = quad P (vis e T) :=
    shadow_quad P (vis_sup T)
  rw [← ht,quad_scale,← he.actual,quad_scale,hq]

theorem retained_misses (g : Mesh L n h) (i : Torus n) (b : Bool) :
    Disjoint (retained g b (vertex g i) ∅) (sector g i b) := by
  exact Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_compl.mp hx)
    (Finset.mem_union_left _ (Finset.mem_inter.mpr (Finset.mem_inter.mp hy).symm))

theorem retained_swap (ht : Supported e (retained g b (vertex g i) ∅) T) :
    reroute true (centralSites g i) (wire e (vertex g i) T) = wire e (sector g i (!b)) T := by
  have he : wire e (vertex g i) T = wire e (sector g i (!b) ∪ centralSites g i) T := by
    apply wire_same ht
    intro x hx
    have h₁ := Finset.disjoint_left.mp (retained_misses g i b) hx
    cases b <;> simp only [sector,centralSites,Finset.mem_union,Finset.mem_sdiff,
      Finset.mem_inter,Bool.not_true,Bool.not_false] at h₁ ⊢ <;> tauto
  have hr : reroute true (centralSites g i) (wire e (sector g i (!b)) T) =
      wire e (sector g i (!b) ∪ centralSites g i) T :=
    reroute_drawn (sector_central g i (!b)).symm true T
  rw [he,← hr,reroute_back]

theorem retained_weight (he : Exposed g f i b Z Y G W A U P)
    (ht : Supported e (retained g b (vertex g i) ∅) T) :
    quad (amp G W) T = quad (inverseDim e • P) (wire e (sector g i (!b)) T) := by
  have hc := commute_of ht he.gate (retained_misses ..)
  rw [old_weight he,map_mul]
  exact quad_unitary (wire_rotation _ he.unitary) (hc.map _) _

theorem other_weight (he : Exposed g f i b Z Y G W A U P)
    (ht : Supported e (retained g (!b) (vertex g i) ∅) T) :
    quad (amp G W) T = quad A (T*U) := by
  have hs := (supported_prod _ _ _ _ ht he.gate).1
  rw [old_weight he,wire_vis hs (Finset.disjoint_union_left.mpr
    ⟨retained_misses ..,(sectors_disjoint g i b).symm⟩),face_weight he]

end TwoD.X
