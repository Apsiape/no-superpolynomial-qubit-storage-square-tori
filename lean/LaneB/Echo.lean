import LaneB.Conjugate
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

theorem echo_near (Q D : Op ι) (x : ℝ) (h : IsUnit D) (hx : ‖Q*D-D*Q‖ ≤ x) :
    ‖D⁻¹*Q*D-Q‖ ≤ ‖D⁻¹‖*x := by
  have he : D⁻¹ * (Q*D-D*Q) = D⁻¹*Q*D-Q := by
    rw [mul_sub,← mul_assoc,← mul_assoc,
      Matrix.nonsing_inv_mul D (D.isUnit_iff_isUnit_det.mp h),one_mul]
  rw [← he]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))

theorem echo_far (a b C : ℝ) (h : 0 < a) :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, Real.exp (b*|t| - a*M*(1+|t|)) ≤ Real.exp (-C*(1+|t|)) := by
  refine ⟨(|b|+|C|+1)/a,by positivity,fun t => Real.exp_le_exp.mpr ?_⟩
  rw [mul_div_cancel₀ _ h.ne']
  nlinarith [le_abs_self b,le_abs_self C,abs_nonneg t,abs_nonneg b]

theorem left_from_deriv {H f : ℝ → Op ι} (hh : Continuous H) (hz : f 0 = 1)
    (hf : ∀ s, HasDerivAt f (H s * f s) s) (t : ℝ) : f t = leftFlow H t := by
  have he (s : ℝ) : HasDerivAt (fun u => rightFlow (-H) u * f u) 0 s := by
    convert! (right_deriv hh.neg s).mul (hf s) using 1
    simp [mul_assoc]
  have ht := at_zero_of_const he t
  rw [hz,right_zero,one_mul] at ht
  calc
    _ = leftFlow H t * rightFlow (-H) t * f t := by
      rw [mul_eq_one_comm.mp (inverse_flow hh t),one_mul]
    _ = _ := by rw [mul_assoc,ht,mul_one]

theorem wave_cancel (H : Op ι) (t : ℝ) : wave H t * wave H (-t) = 1 := by
  have he (s : ℝ) : HasDerivAt (fun u => wave H (-u) * wave H u) 0 s := by
    convert! (wave_deriv_neg H s).mul (wave_deriv H s) using 1
    simp [mul_assoc]
  apply mul_eq_one_comm.mp
  simpa [wave_zero] using at_zero_of_const he t

def echo (A B : Op ι) (t : ℝ) := wave A (-t) * wave B t

def echoGen (A B : Op ι) (t : ℝ) := Complex.I • evolve A (B-A) (-t)

theorem echo_deriv (A B : Op ι) (t : ℝ) :
    HasDerivAt (echo A B) (echoGen A B t * echo A B t) t := by
  convert! (wave_deriv_neg A t).mul (wave_deriv B t) using 1
  simp only [echoGen,echo,evolve,neg_neg,smul_mul_assoc,mul_smul_comm,← smul_neg,← smul_add]
  rw [mul_assoc (wave A (-t) * (B-A)),← mul_assoc (wave A t),wave_cancel,one_mul]
  congr 1
  noncomm_ring

theorem echo_cont (A B : Op ι) : Continuous (echoGen A B) := by
  have hc : Continuous (evolve A (B-A)) :=
    continuous_iff_continuousAt.mpr fun t => (evolve_deriv _ _ t).continuousAt
  exact (continuous_const (y := Complex.I)).smul (hc.comp continuous_id.neg)

theorem echo_flow (A B : Op ι) (t : ℝ) : echo A B t = leftFlow (echoGen A B) t :=
  left_from_deriv (echo_cont A B) (by simp [echo,wave_zero]) (echo_deriv A B) t

theorem echo_trans (A B C : Op ι) (t : ℝ) : echo A B t * echo B C t = echo A C t := by
  unfold echo
  rw [mul_assoc,← mul_assoc (wave B t),wave_cancel,one_mul]

theorem echo_unitary {A B : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (t : ℝ) : echo A B t ∈ unitary (Op ι) :=
  Submonoid.mul_mem _ (wave_unitary ha _) (wave_unitary hb _)

end TwoD.B
