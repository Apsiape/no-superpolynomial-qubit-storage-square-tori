import LaneD.Return
import LaneB.Auxiliary
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B

def discardC : Op (ι × κ) →L[ℂ] Op ι :=
  LinearMap.toContinuousLinearMap {
    toFun := trOut
    map_add' := by intros; ext; simp only [trOut,of_apply,Matrix.add_apply,Finset.sum_add_distrib]
    map_smul' := by intros; ext; simp only [trOut,of_apply,Matrix.smul_apply,
      RingHom.id_apply,Finset.smul_sum] }

theorem trace_discard (X : Op (ι × κ)) : trace (trOut X) = trace X := by
  simp only [trace,trOut,of_apply,diag_apply,Fintype.sum_prod_type]

theorem pair_discard (T : Op (ι × κ)) (A : Op ι) (V : Op κ) :
    trace (trOut (T * external ι V) * A) = trace (T * (A ⊗ₖ V)) := by
  rw [← trOut_right,trace_discard,mul_assoc]
  change trace (T * (((1:Op ι) ⊗ₖ V) * (A ⊗ₖ (1:Op κ)))) = _
  rw [← mul_kronecker_mul,one_mul,mul_one]

theorem op_tensor (X : Op ι) (Y : Op κ) : ‖X ⊗ₖ Y‖ ≤ ‖X‖ * ‖Y‖ := by
  have he : X ⊗ₖ Y = liftR κ X * external ι Y := by
    change _ = (X ⊗ₖ (1:Op κ)) * ((1:Op ι) ⊗ₖ Y)
    rw [← mul_kronecker_mul,one_mul,mul_one]
  rw [he]
  exact (norm_mul_le _ _).trans
    (mul_le_mul (lift_norm _) (external_norm _) (norm_nonneg _) (norm_nonneg _))

def reducedTest (f : ℂ → Op (ι × κ)) (σ : Op κ) (z : ℂ) :=
  trOut (f z * external ι (powM σ z))

theorem dual_reduced {f : ℂ → Op (ι × κ)} (hf : DualTest f)
    {σ : Op κ} (hp : σ.PosDef) (ht : trace σ = 1) : DualTest (reducedTest f σ) := by
  refine ⟨slab_map discardC (slab_mul hf.slab (slab_map (external ι)
    (slab_pow σ id id differentiable_id continuous_id (fun _ => rfl)))),?_,?_⟩
  · intro z hz X
    rw [reducedTest,pair_discard]
    exact (hf.left z hz _).trans ((op_tensor _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (unitary_bound (powM_unitary σ hz))))
  · intro z hz
    have hs : hsSq (powM σ z)ᴴ = 1 := by
      rw [← hs_sq,hs_adj,powM_mid_hs hp ht hz,one_pow]
    have h := trOut_hs (f z) _ hs
    rw [conjTranspose_conjTranspose] at h
    exact h.trans (hf.mid z hz)

theorem tested_tensor {X : Op ι} {z : ℂ} {B : ℝ} (hx : Tested z X B)
    {σ : Op κ} (hp : σ.PosDef) (ht : trace σ = 1) :
    Tested z (X ⊗ₖ powM σ z) B := by
  intro f hf
  rw [← pair_discard]
  exact hx (reducedTest f σ) (dual_reduced hf hp ht)

theorem powM_slab {l u : ℝ} (X : Op ι) : OnStrip l u (powM X) :=
  slab_pow X id id differentiable_id continuous_id fun _ => rfl

theorem lift_ce (K : Op ι) (z : ℂ) : liftR κ (ce K z) = ce (liftR κ K) z := by
  rw [ce,lift_exp,ce,show liftR κ (z • K) = z • liftR κ K from map_smul (liftC κ) _ _]

theorem external_ce (K : Op κ) (z : ℂ) : external ι (ce K z) = ce (external ι K) z := by
  rw [ce,external_exp,ce,map_smul]

def combined (K : Op ι) (H : Op κ) := liftR κ K + external ι H

theorem combined_herm {K : Op ι} {H : Op κ} (hk : K.IsHermitian) (hh : H.IsHermitian) :
    (combined K H).IsHermitian := (lift_herm hk).add (external_herm hh)

theorem combined_ce (K : Op ι) (H : Op κ) (z : ℂ) :
    ce (combined K H) z = ce K z ⊗ₖ ce H z := by
  have hc : Commute (liftR κ K) (external ι H) := by
    change (K ⊗ₖ (1:Op κ)) * ((1:Op ι) ⊗ₖ H) = ((1:Op ι) ⊗ₖ H) * (K ⊗ₖ (1:Op κ))
    rw [← mul_kronecker_mul,← mul_kronecker_mul,one_mul,one_mul,mul_one,mul_one]
  rw [combined,ce,smul_add,Matrix.exp_add_of_commute _ _ ((hc.smul_left z).smul_right z)]
  change ce (liftR κ K) z * ce (external ι H) z = _
  rw [← lift_ce,← external_ce]
  change (ce K z ⊗ₖ (1:Op κ)) * ((1:Op ι) ⊗ₖ ce H z) = _
  rw [← mul_kronecker_mul,mul_one,one_mul]

theorem powM_tensor {ρ : Op ι} {σ : Op κ} (hp : ρ.PosDef) (hq : σ.PosDef) (z : ℂ) :
    powM (ρ ⊗ₖ σ) z = powM ρ z ⊗ₖ powM σ z := by
  let K := combined (CFC.log ρ) (CFC.log σ)
  have h : NormedSpace.exp K = ρ ⊗ₖ σ := by
    have he := combined_ce (CFC.log ρ) (CFC.log σ) 1
    simpa only [ce,one_smul,CFC.exp_log _ hp.isStrictlyPositive,
      CFC.exp_log _ hq.isStrictlyPositive] using he
  rw [powM,← h,CFC.log_exp K (show IsSelfAdjoint K from combined_herm (log_herm ρ) (log_herm σ))]
  exact combined_ce _ _ _

end TwoD.D
