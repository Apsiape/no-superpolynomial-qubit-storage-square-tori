import LaneB.Jump
import LaneB.BandRecovery
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


theorem sim_complex (D X : Op ι) (z : ℂ) : similarity D (z • X) = z • similarity D X := by
  rw [similarity_apply,Matrix.mul_smul,Matrix.smul_mul,similarity_apply]

theorem bottom_cost {F : ℂ → Op ι} (D : Op ι) {B v : ℝ} (hb : 0 ≤ B)
    (h : ∀ t : ℝ, ‖similarity D (F (bottom t))‖ ≤ B * Real.exp (v*|t|)) (t : ℝ) :
    ‖similarity D (kernelPole F t)‖ ≤ (4 * Real.exp (1/4+v^2/2)*B) * (1+t^2)⁻¹ := by
  have hn : 1/2 ≤ ‖bottom t‖ := by
    simpa [bottom] using Complex.abs_im_le_norm (bottom t)
  have he : (-(bottom t)^2).re = 1/4-t^2 := by
    rw [Complex.neg_re,pow_two (bottom t),Complex.mul_re]
    norm_num [bottom]
    ring
  rw [kernelPole,sim_complex,norm_smul,norm_div,Complex.norm_exp,he]
  apply (mul_le_mul (div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) hn)
    (h t) (norm_nonneg _) (by positivity)).trans
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have h1 := mul_le_mul_of_nonneg_right (exp_quadratic t v) hb
  rw [Real.exp_add (1/4-t^2)] at h1
  linarith

theorem split_similarity {F : ℂ → Op ι} (hf : Differentiable ℂ F) (hm : mild F)
    (D : Op ι) {B v : ℝ} (hb : 0 ≤ B)
    (h : ∀ t : ℝ, ‖similarity D (F (bottom t))‖ ≤ B * Real.exp (v*|t|)) :
    ‖similarity D (splitOp F)‖ ≤ 2 * Real.exp (1/4+v^2/2)*B := by
  have hp := Real.pi_pos
  rw [splitOp,sim_complex,norm_smul,norm_div,norm_neg,Complex.norm_I,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg hp.le,show ‖(2:ℂ)‖ = 2 by norm_num,one_div,
    inv_mul_le_iff₀ (by positivity),← (similarity D).integral_comp_comm (pole_int hf hm)]
  apply (norm_integral_le_of_norm_le
    (integrable_inv_one_add_sq.const_mul (4*Real.exp (1/4+v^2/2)*B))
      (ae_of_all _ (bottom_cost D hb h))).trans_eq
  rw [integral_const_mul,integral_univ_inv_one_add_sq]
  ring


end TwoD.B
