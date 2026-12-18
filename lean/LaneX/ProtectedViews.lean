import LaneX.Unchanged
import LaneB.Branch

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


open TwoD.J (quad Repair withEntrance orderWindow)
variable {Z Y v : Finset (Torus L)} {P : Alg (doubled e)} {A : Alg e}
variable {l u : ℝ}

theorem wire_stored {s : Finset (Torus L)} (hs : s ⊆ v) (T : Alg e) :
    Supported (doubled e) (original s)ᶜ (wire e v T) := by
  apply supported_mono _ (wire_univ v T)
  intro p hp
  apply Finset.mem_compl.mpr
  intro ha
  obtain ⟨hf,hi⟩ := (Finset.mem_filter.mp ha).2
  have hg := ((port_mem p).mp hp).2
  simp [hs hi,hf] at hg

theorem old_exterior (hd : Disjoint Z Y) (hs : Z ∪ Y ⊆ v)
    (R : Repair (sizeOfPart e Z) (sizeOfPart e Y)) (P : Alg (doubled e)) (T : Alg e) :
    quad (inBasis (files e hd).symm (sew R (inBasis (files e hd) P))) (wire e v T) =
      quad P (wire e v T) := by
  rw [← quad_basis (files e hd),inBasis_back,protect_stored hd (sew_old R _) (wire_stored hs T),
    quad_basis]

theorem recovered_face (hd : Disjoint Z Y) (hv : v ⊆ Y)
    (hp : keep (doubled e) (face L) P = vis e A)
    (R : Repair (sizeOfPart e Z) (sizeOfPart e Y)) :
    trFirst (sew R (inBasis (files e hd) (reroute true v (inverseDim e • P)))) =
      withEntrance R (encodeOp hd A) := by
  rw [sew_new,same_input hd hv,archive_face hd hp]
  rfl

theorem new_exterior (hd : Disjoint Z Y) (hv : v ⊆ Y)
    (hp : keep (doubled e) (face L) P = vis e A)
    {R : Repair (sizeOfPart e Z) (sizeOfPart e Y)}
    (hr : orderWindow l u (withEntrance R (encodeOp hd A)) (encodeOp hd A)) (T : Alg e) :
    let O := inBasis (files e hd).symm
      (sew R (inBasis (files e hd) (reroute true v (inverseDim e • P))))
    l*quad A T ≤ quad O (vis e T) ∧ quad O (vis e T) ≤ u*quad A T := by
  dsimp only
  rw [← quad_basis (files e hd) _ (vis e T),inBasis_back,files_vis,quad_new,
    recovered_face hd hv hp,← quad_basis (split3 e hd) A T]
  exact test_band (order_bridge.mp hr) _

theorem two_views (hd : Disjoint Z Y) (hv : v ⊆ Y) {s : Finset (Torus L)} (hs : Z ∪ Y ⊆ s)
    (hP : 0 ≤ P) (hp : keep (doubled e) (face L) P = vis e A)
    {R : Repair (sizeOfPart e Z) (sizeOfPart e Y)}
    (hr : orderWindow l u (withEntrance R (encodeOp hd A)) (encodeOp hd A)) :
    ∃ O : Alg (doubled e), 0 ≤ O ∧
      (∀ T, quad O (wire e s T) = quad (inverseDim e • P) (reroute true v (wire e s T))) ∧
      ∀ T, l*quad A T ≤ quad O (vis e T) ∧ quad O (vis e T) ≤ u*quad A T := by
  let P' := reroute true v (inverseDim e • P)
  have h' : 0 ≤ P' := ((smul_nonneg (dim_pos e).le hP).posSemidef.submatrix _).nonneg
  have hx : 0 ≤ inBasis (files e hd) P' := (h'.posSemidef.submatrix _).nonneg
  refine ⟨_,((sew_pos R hx).posSemidef.submatrix (files e hd).symm).nonneg,?_,
    new_exterior hd hv hp hr⟩
  exact fun T => (old_exterior hd hs R P' T).trans (reroute_quad ..)

end TwoD.X
