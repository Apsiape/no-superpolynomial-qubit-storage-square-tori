import LaneD.CoastPatch
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

def turnRef (U : Op ι) (ρ : Op (ι × κ)) := amp (liftR κ U) ρ

theorem turn_adj (U : Op ι) (ρ : Op (ι × κ)) : turnRef Uᴴ ρ = amp (liftR κ U)ᴴ ρ := by
  rw [turnRef,lift_adj]

theorem turn_channel {U : Op ι} (hu : U ∈ unitary (Op ι)) :
    ∃ E : Channel ι ι, (∀ X : Op (ι × κ), amplify E.act X = turnRef U X) ∧
      (∀ X, adjAct E X = Uᴴ*X*U) := by
  obtain ⟨E,he,hf⟩ := from_unitary hu
  have hm : E.act = conjugateC U := funext he
  exact ⟨E,fun X => by rw [hm,amplify_conjugate];rfl,hf⟩

theorem turn_within {U : Op ι} (hu : U ∈ unitary (Op ι)) {δ : ℝ} {X Y : Op (ι × κ)}
    (h : Within δ X Y) : Within δ (turnRef U X) (turnRef U Y) := by
  obtain ⟨E,he,_⟩ := turn_channel (κ := κ) hu
  rw [← he,← he]
  exact wide_contract E h

theorem turn_cancel {U : Op ι} (hu : U ∈ unitary (Op ι)) (X : Op (ι × κ)) :
    turnRef U (turnRef Uᴴ X) = X := by
  rw [turn_adj,turnRef,amp,amp,conjTranspose_conjTranspose,← mul_assoc,← mul_assoc,
    show liftR κ U * (liftR κ U)ᴴ = 1 from (lift_unitary hu).2,one_mul,mul_assoc,
    show liftR κ U * (liftR κ U)ᴴ = 1 from (lift_unitary hu).2,mul_one]

theorem turn_distance {U V : Op ι} (hu : U ∈ unitary _) (hv : V ∈ unitary _) {δ : ℝ}
    (he : ‖U-V‖ ≤ δ) {ρ : Op (ι × κ)} (hp : IsState ρ) :
    Within (2*δ) (turnRef Uᴴ ρ) (turnRef Vᴴ ρ) := by
  let X := CFC.sqrt ρ
  have hm : X*Xᴴ = ρ := sqrt_gram ρ hp.1.nonneg
  have hx : hs X = 1 := by
    have h : (hs X)^2 = 1 := by rw [hs_sq,← mass_amp,hm,mass,hp.2];rfl
    nlinarith [hs_nn X]
  have hd : hs ((liftR κ U)ᴴ * X - (liftR κ V)ᴴ * X) ≤ δ := by
    rw [← sub_mul,← conjTranspose_sub,← lift_sub]
    apply (hs_left _ _).trans
    rw [hx,mul_one,Matrix.l2_opNorm_conjTranspose]
    exact (lift_norm _).trans he
  rw [turn_adj,turn_adj,← hm,amp,amp,← mul_assoc,← mul_assoc,
    mul_assoc ((liftR κ U)ᴴ*X),mul_assoc ((liftR κ V)ᴴ*X),← conjTranspose_mul,← conjTranspose_mul]
  exact amplitude_close ((hs_unitary_left ⟨_,unitary_star (lift_unitary hu)⟩ X).trans hx)
    ((hs_unitary_left ⟨_,unitary_star (lift_unitary hv)⟩ X).trans hx) hd

end TwoD.D
