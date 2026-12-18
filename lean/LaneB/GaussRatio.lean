import LaneB.StripShift
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

def low : Set ℝ := Set.Icc (-1/2) 0

theorem low_eq : low = Set.uIcc (0:ℝ) (-1/2) :=
  (Set.uIcc_of_ge (by norm_num)).symm

def mild (F : ℂ → Op ι) :=
  ∃ C k : ℝ, ∀ z : ℂ, z.im ∈ low → ‖F z‖ ≤ C * Real.exp (k*|z.re|)

def gaussOp (F : ℂ → Op ι) (z : ℂ) := Complex.exp (-z^2) • F z

def regular (F : ℂ → Op ι) (z : ℂ) :=
  dslope (gaussOp F) 0 z + (z+Complex.I)⁻¹ • F 0

theorem gauss_diff {F : ℂ → Op ι} (hf : Differentiable ℂ F) :
    Differentiable ℂ (gaussOp F) := by unfold gaussOp; fun_prop

theorem plus_i_ne {z : ℂ} (hz : z.im ∈ low) : z+Complex.I ≠ 0 := by
  intro h
  have he := congrArg Complex.im h
  simp at he
  linarith [hz.1]

theorem regular_diff {F : ℂ → Op ι} (hf : Differentiable ℂ F)
    {z : ℂ} (hz : z.im ∈ low) : DifferentiableAt ℂ (regular F) z := by
  have h1 : Differentiable ℂ (dslope (gaussOp F) 0) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
      (gauss_diff hf).differentiableOn)
  have h2 : DifferentiableAt ℂ (fun w => (w+Complex.I)⁻¹) z :=
    (differentiableAt_id.add_const _).inv (plus_i_ne hz)
  exact (h1 z).add (h2.smul (differentiableAt_const _))

theorem regular_eq (F : ℂ → Op ι) {z : ℂ} (hz : z ≠ 0) :
    regular F z = (Complex.exp (-z^2) / z) • F z -
      (z⁻¹ - (z+Complex.I)⁻¹) • F 0 := by
  rw [regular,dslope_of_ne _ hz,slope,sub_zero,gaussOp,gaussOp]
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,neg_zero,
    Complex.exp_zero,one_smul,vsub_eq_sub,smul_sub,smul_smul,sub_smul,div_eq_mul_inv,mul_comm z⁻¹]
  abel

theorem exp_quadratic (x k : ℝ) :
    (1+x^2) * Real.exp (1/4 - x^2 + k*|x|) ≤ 2 * Real.exp (1/4 + k^2/2) := by
  have h : 1+x^2 ≤ 2*Real.exp (x^2/2) := by linarith [Real.add_one_le_exp (x^2/2)]
  apply (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (k-|x|),sq_abs x]

theorem gauss_control {F : ℂ → Op ι} (hb : mild F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.im ∈ low →
      (1+z.re^2) * ‖gaussOp F z‖ ≤ C := by
  obtain ⟨C,k,h⟩ := hb
  have hc : 0 ≤ C := by
    simpa using (norm_nonneg _).trans (h 0 (by norm_num [low]))
  refine ⟨C * (2 * Real.exp (1/4 + k^2/2)),by positivity,?_⟩
  intro z hz
  have he : (-z^2).re ≤ 1/4 - z.re^2 := by
    rw [Complex.neg_re,pow_two z,Complex.mul_re]
    nlinarith [hz.1,hz.2]
  rw [gaussOp,norm_smul,Complex.norm_exp]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_exp.mpr he) (h z hz)
    (norm_nonneg _) (Real.exp_pos _).le) (by positivity : 0 ≤ 1+z.re^2)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (exp_quadratic z.re k) hc)
  rw [Real.exp_add (1/4-z.re^2)]
  exact le_of_eq (by ring)

end TwoD.B
