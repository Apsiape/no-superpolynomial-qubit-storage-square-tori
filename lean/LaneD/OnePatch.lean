import LaneD.Contract
import LaneD.Path
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000

theorem undo_estimate {K S U F R : Op ι} (hu : U ∈ unitary (Op ι)) (hf : F * R = 1)
    (hw : A.move K (1/2) (U * S * Uᴴ) = R * S * F) (Q : Op ι) :
    hs (bracket S (Uᴴ * Q * R)) ≤ hs (err K (1/2) Q (U * S * Uᴴ)) * ‖R‖ := by
  rw [remove_filters (show Uᴴ * U = 1 from hu.1) hf hw]
  apply (hs_right _ _).trans
  rw [show hs (Uᴴ * err K (1/2) Q (U * S * Uᴴ)) = hs (err K (1/2) Q (U * S * Uᴴ))
    from hs_unitary_left (star (⟨U,hu⟩ : Matrix.unitaryGroup ι ℂ)) _]

/-- Section 17, from the square-root estimate to the one-patch amplitude.
The type κ includes the exterior and the spectator, with arbitrary dimension. -/
theorem one_patch {ψ U F R : Op (ι × κ)} {g : Op ι} {K G₀ : Op ((ι × κ) × ι)}
    (hu : U ∈ unitary (Op (ι × κ))) (hf : F * R = 1)
    (hg : trace (gᴴ * g) = 1) (hp : hs ψ = 1)
    (hcut : ce K (-(1/2)) = B.liftR ι U * G₀ * B.liftR ι F)
    (hsw : Commute (patchSwap ι κ) G₀)
    {B₀ ε : ℝ} (hr : ‖R‖ ≤ B₀) (hb : ‖F‖ ≤ B₀)
    (he : hs (err K (1/2) (ψ ⊗ₖ g)
      (B.liftR ι U * patchSwap ι κ * (B.liftR ι U)ᴴ)) ≤ ε) :
    ∃ Z : Op κ, hs Z ≤ B₀ ∧ hs (ψ - U * (g ⊗ₖ Z) * F) ≤ B₀^2 * ε := by
  let D := Uᴴ * ψ * R
  have hul : B.liftR ι U ∈ unitary _ := B.lift_unitary hu
  have hfl : B.liftR ι F * B.liftR ι R = 1 := by rw [← B.lift_mul,hf,B.lift_one]
  have hw := extra (show (B.liftR ι U)ᴴ * B.liftR ι U = 1 from hul.1) hfl hcut hsw
  have hd : hs D ≤ B₀ := by
    apply (hs_right _ _).trans
    rw [show hs (Uᴴ * ψ) = hs ψ from hs_unitary_left
      (star (⟨U,hu⟩ : Matrix.unitaryGroup (ι × κ) ℂ)) ψ,hp,one_mul]
    exact hr
  have h := undo_estimate hul hfl hw (ψ ⊗ₖ g)
  have ht : (B.liftR ι U)ᴴ * (ψ ⊗ₖ g) * B.liftR ι R = D ⊗ₖ g := by
    rw [← B.lift_adj,B.liftR,B.liftR,← mul_kronecker_mul,← mul_kronecker_mul,one_mul,mul_one]
  rw [ht] at h
  have hc := h.trans (mul_le_mul he (B.lift_norm R |>.trans hr) (norm_nonneg _)
    ((hs_nn _).trans he))
  obtain ⟨Z,hz,hc'⟩ := patch_contraction D hg
  refine ⟨Z,hz.trans hd,?_⟩
  have hu' : U * Uᴴ = 1 := hu.2
  have hi : R * F = 1 := mul_eq_one_comm.mp hf
  have hi' : ψ - U * (g ⊗ₖ Z) * F = U * (D - g ⊗ₖ Z) * F := by
    rw [mul_sub,sub_mul]
    simp only [D,mul_assoc]
    rw [← mul_assoc U Uᴴ,hu',one_mul,hi,mul_one]
  rw [hi']
  apply (hs_right _ _).trans
  rw [show hs (U * (D - g ⊗ₖ Z)) = hs (D - g ⊗ₖ Z) from hs_unitary_left ⟨U,hu⟩ _]
  convert mul_le_mul (hc'.trans hc) hb (norm_nonneg F) ((hs_nn _).trans (hc'.trans hc)) using 1
  ring

end TwoD.D
