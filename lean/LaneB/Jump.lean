import LaneB.Pole
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


theorem imag_jump (t : ℝ) :
    ((t:ℂ)+Complex.I)⁻¹ - ((t:ℂ)-Complex.I)⁻¹ =
      ((1+t^2)⁻¹:ℝ) • (-2*Complex.I) := by
  have h1 : (t:ℂ)+Complex.I ≠ 0 := by intro h; simpa using congrArg Complex.im h
  have h2 : (t:ℂ)-Complex.I ≠ 0 := by intro h; simpa using congrArg Complex.im h
  have h3 : 1+(t:ℂ)^2 ≠ 0 := by exact_mod_cast (show 1+t^2 ≠ 0 by positivity)
  rw [Complex.real_smul]
  push_cast
  rw [inv_mul_eq_div,eq_div_iff h3]
  field_simp
  linear_combination -2*Complex.I*Complex.I_sq

theorem regular_jump {F : ℂ → Op ι} (hh : ∀ t : ℝ, (F t).IsHermitian)
    {t : ℝ} (ht : t ≠ 0) :
    regular F t - (regular F t)ᴴ = ((1+t^2)⁻¹:ℝ) • ((-2*Complex.I) • F 0) := by
  have h0 : (F 0)ᴴ = F 0 := by simpa using (hh 0).eq
  rw [regular_eq F (by exact_mod_cast ht),conjTranspose_sub,conjTranspose_smul,
    conjTranspose_smul,h0,(hh t).eq]
  simp only [Complex.star_def,map_div₀,← Complex.exp_conj,map_neg,map_pow,Complex.conj_ofReal,
    map_sub,map_add,map_inv₀,Complex.conj_I,← sub_eq_add_neg]
  rw [← smul_assoc,← imag_jump]
  simp only [sub_smul]
  abel

theorem regular_skew {F : ℂ → Op ι} (hf : Differentiable ℂ F) (hb : mild F)
    (hh : ∀ t : ℝ, (F t).IsHermitian) :
    (∫ t : ℝ, regular F t) - (∫ t : ℝ, regular F t)ᴴ = (-2*Real.pi*Complex.I) • F 0 := by
  let J : Op ι →L[ℝ] Op ι := ContinuousLinearMap.id ℝ _ - (starL' ℝ).toContinuousLinearMap
  change J (∫ t : ℝ, regular F t) = _
  rw [← J.integral_comp_comm (regular_real_int hf hb)]
  have he : (fun t : ℝ => J (regular F t)) =ᵐ[volume]
      (fun t : ℝ => ((1+t^2)⁻¹:ℝ) • ((-2*Complex.I) • F 0)) := by
    filter_upwards [volume.ae_ne (0:ℝ)] with t ht
    exact regular_jump hh ht
  rw [integral_congr_ae he,integral_smul_const,integral_univ_inv_one_add_sq,
    ← smul_assoc,Complex.real_smul]
  congr 1
  ring

theorem pole_skew {F : ℂ → Op ι} (hf : Differentiable ℂ F) (hb : mild F)
    (hh : ∀ t : ℝ, (F t).IsHermitian) :
    (∫ t : ℝ, kernelPole F t) - (∫ t : ℝ, kernelPole F t)ᴴ = (2*Real.pi*Complex.I) • F 0 := by
  have h0 : (F 0)ᴴ = F 0 := by simpa using (hh 0).eq
  rw [pole_move hf hb,conjTranspose_add,conjTranspose_smul,h0,add_sub_add_comm,
    regular_skew hf hb hh,← sub_smul,← add_smul]
  simp only [Complex.star_def,map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I]
  congr 1
  ring

def splitOp (F : ℂ → Op ι) := (-Complex.I/(2*Real.pi)) • ∫ t : ℝ, kernelPole F t

theorem split (F : ℂ → Op ι) (hf : Differentiable ℂ F)
    (hh : ∀ t : ℝ, (F t).IsHermitian) (hb : mild F) :
    splitOp F + (splitOp F)ᴴ = F 0 := by
  have he : star (-Complex.I/(2*Real.pi)) = -(-Complex.I/(2*Real.pi)) := by
    simp [neg_div]
  rw [splitOp,conjTranspose_smul,he,neg_smul,← sub_eq_add_neg,← smul_sub,pole_skew hf hb hh,smul_smul]
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [show -Complex.I/(2*Real.pi)*(2*Real.pi*Complex.I) = 1 by
    field_simp; linear_combination -Complex.I_sq,one_smul]


end TwoD.B
