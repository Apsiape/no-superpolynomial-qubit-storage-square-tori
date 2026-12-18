import LaneD.EntropyTime
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 120000

open TwoD.B Complex.HadamardThreeLines

def trC (ι : Type) [Fintype ι] [DecidableEq ι] : Op ι →L[ℂ] ℂ :=
  (Matrix.traceLinearMap ι ℂ ℂ).toContinuousLinearMap

theorem trC_apply (X : Op ι) : trC ι X = trace X := rfl

/-- Complex powers via the exponential of the self-adjoint logarithm. -/
def powM (X : Op ι) := ce (CFC.log X)

theorem powM_zero (X : Op ι) : powM X 0 = 1 := ce_zero _

theorem powM_one {X : Op ι} (hx : X.PosDef) : powM X 1 = X := by
  rw [powM,ce,one_smul,CFC.exp_log X hx.isStrictlyPositive]

theorem powM_add (X : Op ι) (z w : ℂ) :
    powM X (z+w) = powM X z * powM X w := ce_add _ _ _

theorem powM_adj (X : Op ι) (z : ℂ) : (powM X z)ᴴ = powM X (star z) := by
  rw [powM,ce,← Matrix.exp_conjTranspose,conjTranspose_smul,(log_herm X).eq,ce]

theorem powM_diff (X : Op ι) : Differentiable ℂ (powM X) := ce_diff _

theorem powM_deriv (X : Op ι) (z : ℂ) :
    HasDerivAt (powM X) (powM X z * CFC.log X) z := hasDerivAt_exp_smul_const _ _

theorem powM_half_pd (X : Op ι) : (powM X (1/2)).PosDef := by
  rw [powM,show (1:ℂ)/2 = ↑((1:ℝ)/2) by norm_num,ce_real]
  exact boltz_pd (log_herm _) _

theorem powM_sq {X : Op ι} (hx : X.PosDef) :
    powM X (1/2) * powM X (1/2) = X := by
  rw [← powM_add,show (1:ℂ)/2 + 1/2 = 1 by norm_num,powM_one hx]

theorem powM_half {X : Op ι} (hx : X.PosDef) : powM X (1/2) = CFC.sqrt X :=
  (CFC.sqrt_unique (powM_sq hx) (powM_half_pd _).posSemidef.nonneg).symm

theorem powM_gibbs [Nonempty ι] {H : Op ι} (hh : H.IsHermitian) (β : ℝ) :
    powM (gibbs β H) (1/2) = G β H := by
  rw [powM_half (gibbs_pd hh β)]
  exact CFC.sqrt_unique (G_sq hh β) (G_pd hh β).posSemidef.nonneg

theorem powM_unitary (X : Op ι) {z : ℂ} (hz : z.re = 0) :
    powM X z ∈ unitary (Op ι) := by
  have h := Complex.re_add_im z
  rw [hz,Complex.ofReal_zero,zero_add] at h
  rw [← h]
  exact ce_unitary (log_herm X) _

theorem powM_norm (X : Op ι) (z : ℂ) : ‖powM X z‖ = ‖powM X z.re‖ := by
  let U : Matrix.unitaryGroup ι ℂ := ⟨_,ce_unitary (log_herm X) z.im⟩
  conv_lhs => rw [← Complex.re_add_im z,powM_add]
  exact CStarRing.norm_mul_coe_unitary _ U

theorem powM_hs (X : Op ι) (z : ℂ) : hs (powM X z) = hs (powM X z.re) := by
  let U : Matrix.unitaryGroup ι ℂ := ⟨_,ce_unitary (log_herm X) z.im⟩
  conv_lhs => rw [← Complex.re_add_im z,powM_add]
  exact hs_unitary_right U _

theorem powM_mid_hs {X : Op ι} (hx : X.PosDef) (ht : trace X = 1)
    {z : ℂ} (hz : z.re = 1/2) : hs (powM X z) = 1 := by
  rw [powM_hs,hz,show (↑((1:ℝ)/2):ℂ) = 1/2 by norm_num,hs,hsSq,
    (powM_half_pd X).isHermitian.eq,powM_sq hx,ht,Complex.one_re,Real.sqrt_one]

theorem state_test {ρ : Op ι} (hρ : IsState ρ) (A : Op ι) : ‖trace (ρ * A)‖ ≤ ‖A‖ := by
  obtain ⟨V,hv⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.1.nonneg
  rw [star_eq_conjTranspose] at hv
  have hn : hs V = 1 := by rw [hs,hsSq,← hv,hρ.2,Complex.one_re,Real.sqrt_one]
  rw [hv,mul_assoc]
  exact (trace_cs _ _).trans (by rw [hn,one_mul]; simpa only [hn,one_mul] using hs_right V A)

theorem powM_trace {ρ : Op ι} (hp : ρ.PosDef) (ht : trace ρ = 1) {z : ℂ} (hz : z.re = 1)
    (A : Op ι) : ‖trace (powM ρ z * A)‖ ≤ ‖A‖ := by
  have h := unitary_bound (powM_unitary ρ (show (z-1).re = 0 by simp [hz]))
  conv_lhs => rw [← add_sub_cancel_left 1 z,show (1:ℂ)+z-1 = 1+(z-1) by ring,powM_add,powM_one hp,mul_assoc]
  exact (state_test ⟨hp.posSemidef,ht⟩ _).trans
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h))

end TwoD.D
