import LaneB.RegularIntegral
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

def bottom (t : ℝ) : ℂ := (t:ℂ) - Complex.I/2

theorem bottom_ne (t : ℝ) : bottom t ≠ 0 := by
  intro he
  have h := congrArg Complex.im he
  norm_num [bottom] at h

theorem bottom_im (t : ℝ) : (bottom t).im ∈ low := by
  norm_num [bottom,low]

theorem pole_jump (t : ℝ) : (bottom t)⁻¹ - (bottom t + Complex.I)⁻¹ =
    ((1 + (2*t)^2)⁻¹ : ℝ) • ((4:ℂ)*Complex.I) := by
  have hp := plus_i_ne (bottom_im t)
  have h := bottom_ne t
  have hn : (1:ℂ) + (2*(t:ℂ))^2 ≠ 0 := by exact_mod_cast (show (1:ℝ)+(2*t)^2 ≠ 0 by positivity)
  rw [Complex.real_smul]
  push_cast
  rw [inv_mul_eq_div,eq_div_iff hn]
  field_simp
  unfold bottom
  linear_combination Complex.I * Complex.I_sq

def kernelPole (F : ℂ → Op ι) (t : ℝ) :=
  (Complex.exp (-(bottom t)^2) / bottom t) • F (bottom t)

theorem kernelPole_eq (F : ℂ → Op ι) (t : ℝ) : kernelPole F t =
    regular F (bottom t) + ((1+(2*t)^2)⁻¹:ℝ) • (((4:ℂ)*Complex.I) • F 0) := by
  rw [kernelPole,regular_eq F (bottom_ne t),pole_jump,smul_assoc,sub_add_cancel]

theorem regular_bottom_int {F : ℂ → Op ι} (hf : Differentiable ℂ F) (hb : mild F) :
    Integrable fun t : ℝ => regular F (bottom t) := by
  have he (t : ℝ) : bottom t = t+↑(-(1:ℝ)/2)*Complex.I := by
    unfold bottom
    push_cast
    ring
  simp_rw [he]
  exact regular_integrable hf hb (by norm_num [low])

theorem pole_int {F : ℂ → Op ι} (hf : Differentiable ℂ F) (hb : mild F) :
    Integrable (kernelPole F) := by
  rw [show kernelPole F = _ from funext (kernelPole_eq F)]
  exact (regular_bottom_int hf hb).add
    ((integrable_inv_one_add_mul_sq (b := 2) (by norm_num)).smul_const _)

theorem pole_move {F : ℂ → Op ι} (hf : Differentiable ℂ F) (hb : mild F) :
    (∫ t : ℝ, kernelPole F t) = (∫ t : ℝ, regular F t) + (2*Real.pi*Complex.I) • F 0 := by
  simp_rw [kernelPole_eq]
  rw [integral_add (regular_bottom_int hf hb)
    ((integrable_inv_one_add_mul_sq (b := 2) (by norm_num)).smul_const _),
    integral_smul_const,integral_univ_inv_one_add_mul_sq,← smul_assoc,Complex.real_smul]
  congr 1
  · exact regular_shift hf hb
  · rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
    push_cast
    congr 1
    ring

end TwoD.B
