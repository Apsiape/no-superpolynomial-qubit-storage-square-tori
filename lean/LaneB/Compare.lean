import LaneB.Echo
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

def similarity (D : Op ι) := (rightM D).comp (leftM D⁻¹)

theorem similarity_apply (D X : Op ι) : similarity D X = D⁻¹*X*D := rfl

theorem similarity_one {D : Op ι} (hd : IsUnit D) : similarity D 1 = 1 := by
  rw [similarity_apply,mul_one,Matrix.nonsing_inv_mul D (D.isUnit_iff_isUnit_det.mp hd)]

theorem similarity_mul {D : Op ι} (hd : IsUnit D) (X Y : Op ι) :
    similarity D (X*Y) = similarity D X * similarity D Y := by
  simp only [similarity_apply]
  rw [mul_assoc (D⁻¹ * X),← mul_assoc D,← mul_assoc D,
    Matrix.mul_nonsing_inv D (D.isUnit_iff_isUnit_det.mp hd),one_mul]
  simp only [mul_assoc]

theorem similarity_fixed {D X : Op ι} (hd : IsUnit D) (h : Commute X D) :
    similarity D X = X := by
  rw [similarity_apply,mul_assoc,h.eq,← mul_assoc,
    Matrix.nonsing_inv_mul D (D.isUnit_iff_isUnit_det.mp hd),one_mul]

theorem similar_flow {H : ℝ → Op ι} (hh : Continuous H) {D : Op ι} (hd : IsUnit D)
    (t : ℝ) : similarity D (leftFlow H t) = leftFlow (similarity D ∘ H) t := by
  apply left_from_deriv (f := similarity D ∘ leftFlow H) ((similarity D).continuous.comp hh)
  · rw [Function.comp_apply,left_zero,similarity_one hd]
  · intro u
    rw [Function.comp_apply,Function.comp_apply,← similarity_mul hd]
    exact (similarity D).hasFDerivAt.comp_hasDerivAt u (left_deriv hh u)

def relativeGen (H J : ℝ → Op ι) (s : ℝ) := similarity (leftFlow H s) (J s-H s)

theorem relative_cont {H J : ℝ → Op ι} (hh : Continuous H) (hj : Continuous J) :
    Continuous (relativeGen H J) := by
  have hl : Continuous (leftFlow H) :=
    continuous_iff_continuousAt.mpr fun t => (left_deriv hh t).continuousAt
  have hr : Continuous (rightFlow (-H)) :=
    continuous_iff_continuousAt.mpr fun t => (right_deriv hh.neg t).continuousAt
  unfold relativeGen
  simp_rw [similarity_apply,left_inv hh]
  exact (hr.mul (hj.sub hh)).mul hl

theorem relative_flow {H J : ℝ → Op ι} (hh : Continuous H) (hj : Continuous J) (t : ℝ) :
    rel (leftFlow H t) (leftFlow J t) = leftFlow (relativeGen H J) t :=
  left_from_deriv (relative_cont hh hj) (by simp [rel,left_zero]) (rel_deriv hh hj) t

theorem flow_minus_one {H : ℝ → Op ι} {t c : ℝ} (hc : 0 ≤ c)
    (h : ∀ s ∈ Set.uIcc 0 t, ‖H s‖ ≤ c) :
    ‖leftFlow H t - 1‖ ≤ Real.exp (c*|t|)-1 := by
  have h1 : ‖(1 : Op ι)‖ ≤ 1 := by
    simpa using product_norm (ι := ι) (m := 0) (fun _ => 1) (by intro i; exact Fin.elim0 i)
  have hp : 0 ≤ Real.exp (c*|t|)-1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  refine le_trans (prop_deviation _ _ _ hc ?_) (mul_le_of_le_one_left hp h1)
  intro s hs X
  exact (norm_mul_le (H s) X).trans (mul_le_mul_of_nonneg_right (h s hs) (norm_nonneg _))

theorem flow_residual {H J : ℝ → Op ι} (hh : Continuous H) (hj : Continuous J)
    {t c : ℝ} (hc : 0 ≤ c) (h : ∀ s ∈ Set.uIcc 0 t, ‖relativeGen H J s‖ ≤ c) :
    ‖leftFlow J t - leftFlow H t‖ ≤ ‖leftFlow H t‖ * (Real.exp (c*|t|)-1) ∧
    ‖leftFlow J t‖ ≤ ‖leftFlow H t‖ * Real.exp (c*|t|) := by
  have he : leftFlow J t = leftFlow H t * leftFlow (relativeGen H J) t := by
    rw [← relative_flow hh hj,rel,← mul_assoc,left_inv hh,
      mul_eq_one_comm.mp (inverse_flow hh t),one_mul]
  rw [he]
  constructor
  · rw [← mul_sub_one]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (flow_minus_one hc h) (norm_nonneg _))
  · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (flow_norm hc h).1 (norm_nonneg _))

end TwoD.B
