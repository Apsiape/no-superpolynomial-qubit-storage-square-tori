import LaneD.LineFloor
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

open TwoD.A TwoD.B

def conjugateC (U : Op ι) : SuperC ι :=
  ((ContinuousLinearMap.mul ℂ (Op ι)).flip Uᴴ).comp (ContinuousLinearMap.mul ℂ (Op ι) U)

theorem conjugateC_eval (U X : Op ι) : conjugateC U X = U * X * Uᴴ := rfl

theorem rot_unitary {H : Op ι} (hh : H.IsHermitian) (Q : Rotations H) :
    ∃ U : Op ι, U ∈ unitary (Op ι) ∧ conjugateC U = rotMap Q := by
  let : ProperSpace (Op ι) := FiniteDimensional.proper ℂ _
  have hk : IsCompact (unitary (Op ι) : Set (Op ι)) := by
    refine (isCompact_closedBall (0:Op ι) 1).of_isClosed_subset ?_ ?_
    · exact (isClosed_eq (continuous_id.star.mul continuous_id) continuous_const).inter
        (isClosed_eq (continuous_id.mul continuous_id.star) continuous_const)
    · intro U hu
      rw [Metric.mem_closedBall,dist_zero_right]
      exact unitary_bound hu
  have hc : Continuous (conjugateC (ι := ι)) := by
    let l := ContinuousLinearMap.mul ℂ (Op ι)
    exact (l.flip.continuous.comp continuous_id.star).clm_comp l.continuous
  refine closure_minimal (t := conjugateC '' (unitary (Op ι) : Set (Op ι)))
    ?_ (hk.image hc).isClosed Q.property
  rintro _ ⟨t,rfl⟩
  let U := ce H (Complex.I*t)
  have hu : U ∈ unitary (Op ι) := by unfold U;rw [mul_comm];exact ce_unitary hh t
  refine ⟨U,hu,?_⟩
  ext1 X
  rw [conjugateC_eval,rot_apply,move]
  have he : Uᴴ = ce H (-(Complex.I*t)) := by
    unfold U ce
    rw [← Matrix.exp_conjTranspose,conjTranspose_smul,hh.eq]
    simp
  rw [he]

theorem rot_gibbs [Nonempty ι] {H : Op ι} (hh : H.IsHermitian) (β : ℝ)
    (Q : Rotations H) : rotMap Q (gibbs β H) = gibbs β H := by
  let X := gibbs β H
  refine closure_minimal (s := range (rotation H)) (t := {T : SuperC ι | T X = X})
    ?_ (isClosed_eq (continuous_id.clm_apply continuous_const) continuous_const) Q.property
  rintro _ ⟨t,rfl⟩
  change rotation H t (gibbs β H) = gibbs β H
  rw [rot_apply,← G_sq hh,move_mul,move_G]

theorem amplify_conjugate (U : Op ι) (X : Op (ι × κ)) :
    amplify (conjugateC U) X = conjugateC (liftR κ U) X := by
  refine block_ext fun i j => ?_
  rw [block_amplify,conjugateC_eval,conjugateC_eval,← lift_adj]
  simp only [liftR,block_right,block_left]

theorem conj_prod {U : Op ι} (hu : U ∈ unitary (Op ι)) (X Y : Op ι) :
    conjugateC U (X*Y) = conjugateC U X * conjugateC U Y := by
  simp only [conjugateC_eval,mul_assoc]
  rw [← mul_assoc Uᴴ U,show Uᴴ * U = 1 from hu.1,one_mul]

theorem conj_exp {U : Op ι} (hu : U ∈ unitary (Op ι)) (X : Op ι) :
    conjugateC U (NormedSpace.exp X) = NormedSpace.exp (conjugateC U X) := by
  have h := Matrix.exp_conj U X (IsUnit.of_mul_eq_one Uᴴ hu.2)
  rw [unitary_inv hu] at h
  exact h.symm

theorem conj_log {U X : Op ι} (hu : U ∈ unitary (Op ι)) (hx : X.PosDef) :
    CFC.log (conjugateC U X) = conjugateC U (CFC.log X) := by
  have hh : IsSelfAdjoint (conjugateC U (CFC.log X)) := by
    change (U * CFC.log X * Uᴴ)ᴴ = _
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,(log_herm X).eq,
      ← mul_assoc,conjugateC_eval]
  have h := CFC.log_exp _ hh
  rw [← conj_exp hu,CFC.exp_log X hx.isStrictlyPositive] at h
  exact h

theorem conj_pd {U X : Op ι} (hu : U ∈ unitary (Op ι)) (hx : X.PosDef) :
    (conjugateC U X).PosDef := by
  have h := hx.conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_of_isUnit (IsUnit.of_mul_eq_one U hu.1))
  change (Uᴴᴴ * X * Uᴴ).PosDef at h
  rwa [conjTranspose_conjTranspose] at h

theorem conj_trace {U : Op ι} (hu : U ∈ unitary (Op ι)) (X : Op ι) :
    trace (conjugateC U X) = trace X := by
  rw [conjugateC_eval,trace_mul_cycle,show Uᴴ * U = 1 from hu.1,one_mul]

theorem conj_power {U X : Op ι} (hu : U ∈ unitary (Op ι)) (hx : X.PosDef) (z : ℂ) :
    powM (conjugateC U X) z = conjugateC U (powM X z) := by
  rw [powM,ce,conj_log hu hx,← map_smul,← conj_exp hu]
  rfl

theorem conj_test {U τ ρ : Op ι} (hu : U ∈ unitary (Op ι))
    (hτ : τ.PosDef) (hp : ρ.PosDef) (hs : conjugateC U τ = τ) (z : ℂ) :
    conjugateC U (kmsTest τ ρ z) = kmsTest τ (conjugateC U ρ) z := by
  rw [kmsTest,conj_prod hu,conj_prod hu,← conj_power hu hτ,← conj_power hu hp,hs,kmsTest]

end TwoD.D
