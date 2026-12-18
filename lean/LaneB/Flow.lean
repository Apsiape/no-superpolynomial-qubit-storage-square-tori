import LaneB.Dyson
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

def leftFlow (H : ℝ → Op ι) :=
  propagator (fun t => ContinuousLinearMap.mul ℝ (Op ι) (H t)) 1

def rightFlow (H : ℝ → Op ι) :=
  propagator (fun t => (ContinuousLinearMap.mul ℝ (Op ι)).flip (H t)) 1

theorem left_deriv {H : ℝ → Op ι} (h : Continuous H) (t : ℝ) :
    HasDerivAt (leftFlow H) (H t * leftFlow H t) t :=
  prop_deriv ((ContinuousLinearMap.mul ℝ (Op ι)).continuous.comp h) _ t

theorem right_deriv {H : ℝ → Op ι} (h : Continuous H) (t : ℝ) :
    HasDerivAt (rightFlow H) (rightFlow H t * H t) t :=
  prop_deriv ((ContinuousLinearMap.mul ℝ (Op ι)).flip.continuous.comp h) _ t

theorem left_zero (H : ℝ → Op ι) : leftFlow H 0 = 1 := prop_zero _ _

theorem right_zero (H : ℝ → Op ι) : rightFlow H 0 = 1 := prop_zero _ _

theorem at_zero_of_const {f : ℝ → Op ι} (h : ∀ t, HasDerivAt f 0 t) (t : ℝ) :
    f t = f 0 := is_const_of_deriv_eq_zero (fun u => (h u).differentiableAt)
      (fun u => (h u).deriv) t 0

theorem inverse_flow {H : ℝ → Op ι} (h : Continuous H) (t : ℝ) :
    rightFlow (-H) t * leftFlow H t = 1 := by
  have he (s : ℝ) : HasDerivAt (fun u => rightFlow (-H) u * leftFlow H u) 0 s := by
    convert! (right_deriv h.neg s).mul (left_deriv h s) using 1
    simp [mul_assoc]
  simpa only [right_zero,left_zero,one_mul] using at_zero_of_const he t

theorem left_unit {H : ℝ → Op ι} (h : Continuous H) (t : ℝ) :
    IsUnit (leftFlow H t) := IsUnit.of_mul_eq_one _ (mul_eq_one_comm.mp (inverse_flow h t))

theorem right_unit {H : ℝ → Op ι} (h : Continuous H) (t : ℝ) :
    IsUnit (rightFlow H t) := by
  have e := inverse_flow h.neg t
  rw [neg_neg] at e
  exact IsUnit.of_mul_eq_one _ e

theorem left_inv {H : ℝ → Op ι} (h : Continuous H) (t : ℝ) :
    (leftFlow H t)⁻¹ = rightFlow (-H) t := Matrix.inv_eq_left_inv (inverse_flow h t)

theorem right_inv {H : ℝ → Op ι} (h : Continuous H) (t : ℝ) :
    (rightFlow H t)⁻¹ = leftFlow (-H) t := by
  apply Matrix.inv_eq_right_inv
  simpa only [neg_neg] using inverse_flow h.neg t

theorem rel_deriv {H J : ℝ → Op ι} (hh : Continuous H) (hj : Continuous J) (t : ℝ) :
    HasDerivAt (fun s => rel (leftFlow H s) (leftFlow J s))
      ((leftFlow H t)⁻¹ * (J t - H t) * leftFlow H t *
        rel (leftFlow H t) (leftFlow J t)) t := by
  simp only [rel,left_inv hh]
  convert! (right_deriv hh.neg t).mul (left_deriv hj t) using 1
  have he := mul_eq_one_comm.mp (inverse_flow hh t)
  rw [mul_assoc _ (leftFlow H t),← mul_assoc (leftFlow H t),he,one_mul,Pi.neg_apply]
  noncomm_ring

theorem two_sided {H J f : ℝ → Op ι} (hh : Continuous H) (hj : Continuous J)
    (hf : ∀ t, HasDerivAt f (H t * f t + f t * J t) t) (t : ℝ) :
    f t = leftFlow H t * f 0 * rightFlow J t := by
  have he (s : ℝ) :
      HasDerivAt (fun u => rightFlow (-H) u * f u * leftFlow (-J) u) 0 s := by
    convert! ((right_deriv hh.neg s).mul (hf s)).mul (left_deriv hj.neg s) using 1
    simp only [Pi.mul_apply,Pi.neg_apply]
    noncomm_ring
  have hc := at_zero_of_const he t
  rw [right_zero,left_zero,one_mul,mul_one] at hc
  have e1 := mul_eq_one_comm.mp (inverse_flow hh t)
  have e2 : leftFlow (-J) t * rightFlow J t = 1 := by
    simpa only [neg_neg] using mul_eq_one_comm.mp (inverse_flow hj.neg t)
  rw [← hc,← mul_assoc,← mul_assoc,e1,one_mul,mul_assoc,e2,mul_one]

theorem flow_norm {H : ℝ → Op ι} {t C : ℝ} (hc : 0 ≤ C)
    (h : ∀ s ∈ Set.uIcc 0 t, ‖H s‖ ≤ C) :
    ‖leftFlow H t‖ ≤ Real.exp (C*|t|) ∧ ‖rightFlow H t‖ ≤ Real.exp (C*|t|) := by
  have h1 : ‖(1:Op ι)‖ ≤ 1 := by
    simpa using product_norm (ι := ι) (m := 0) (fun _ => 1) (by intro i; exact Fin.elim0 i)
  have hp := mul_le_of_le_one_left (Real.exp_pos (C*|t|)).le h1
  constructor
  · refine le_trans (prop_bound _ _ _ hc ?_) hp
    intro s hs X
    exact (norm_mul_le (H s) X).trans (mul_le_mul_of_nonneg_right (h s hs) (norm_nonneg _))
  · refine le_trans (prop_bound _ _ _ hc ?_) hp
    intro s hs X
    exact (norm_mul_le X (H s)).trans ((mul_comm _ _).le.trans
      (mul_le_mul_of_nonneg_right (h s hs) (norm_nonneg _)))

theorem inverse_norm {H : ℝ → Op ι} (hh : Continuous H) {t C : ℝ} (hc : 0 ≤ C)
    (h : ∀ s ∈ Set.uIcc 0 t, ‖H s‖ ≤ C) :
    ‖(leftFlow H t)⁻¹‖ ≤ Real.exp (C*|t|) ∧ ‖(rightFlow H t)⁻¹‖ ≤ Real.exp (C*|t|) := by
  rw [left_inv hh,right_inv hh]
  exact (flow_norm (H := -H) hc (fun s hs => by simpa using h s hs)).symm

end TwoD.B
