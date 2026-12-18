import Interfaces
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.A
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000


open Real

def logRatio (a t : ℝ) := Real.exp (a*t) / (1 + Real.exp (a*t))

theorem ratio_mem (a t : ℝ) : logRatio a t ∈ Ioo (0:ℝ) 1 := by
  unfold logRatio
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

theorem ratio_diff (a t : ℝ) :
    HasDerivAt (logRatio a) (a * logRatio a t * (1-logRatio a t)) t := by
  have he := ((hasDerivAt_id' t).const_mul a).exp
  have hd := he.div (he.const_add 1) (by positivity)
  unfold logRatio
  convert hd using 1
  field_simp

theorem ratio_mono {a : ℝ} (ha : 0 < a) : Monotone (logRatio a) := by
  apply monotone_of_hasDerivAt_nonneg (ratio_diff a)
  intro x
  exact mul_nonneg (mul_nonneg ha.le (ratio_mem a x).1.le) (sub_nonneg.mpr (ratio_mem a x).2.le)

theorem ratio_image {a : ℝ} (ha : 0 < a) : logRatio a '' univ = Ioo 0 1 := by
  ext x
  constructor
  · rintro ⟨y,_,rfl⟩
    exact ratio_mem a y
  · intro hx
    have hx' := sub_pos.mpr hx.2
    refine ⟨Real.log (x/(1-x))/a,mem_univ _,?_⟩
    rw [logRatio,mul_div_cancel₀ _ ha.ne', Real.exp_log (div_pos hx.1 hx')]
    field_simp
    ring

theorem ratio_logs (a t : ℝ) :
    Real.log (logRatio a t) - Real.log (1-logRatio a t) = a*t := by
  rw [← Real.log_div (ratio_mem a t).1.ne' (sub_pos.mpr (ratio_mem a t).2).ne']
  have he : logRatio a t / (1-logRatio a t) = Real.exp (a*t) := by
    have hp := sub_pos.mpr (ratio_mem a t).2
    rw [div_eq_iff hp.ne']
    unfold logRatio
    field_simp
    ring
  rw [he, Real.log_exp]

theorem ratio_cosh (a t : ℝ) :
    (1-logRatio a t) * Real.exp (a*t/2) = (2*Real.cosh (a*t/2))⁻¹ := by
  have he : Real.exp (a*t) = Real.exp (a*t/2) * Real.exp (a*t/2) := by
    rw [← Real.exp_add,add_halves]
  rw [logRatio,he,Real.cosh_eq,Real.exp_neg]
  have h0 := Real.exp_pos (a*t/2)
  field_simp
  ring

def betaFn (z : ℂ) (x : ℝ) : ℂ := (x : ℂ)^(z-1) * (1-(x:ℂ))^(1-z-1)

theorem betaFn_eq (z : ℂ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    (x:ℂ)*(1-x)*betaFn z x =
      (1-(x:ℂ))*Complex.exp (((Real.log x - Real.log (1-x) : ℝ) : ℂ) * z) := by
  have h0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
  have h1 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hx.2).ne'
  push_cast at h1
  unfold betaFn
  rw [Complex.cpow_def_of_ne_zero h0,Complex.cpow_def_of_ne_zero h1,← Complex.exp_add,
    show Complex.log x * (z-1) + Complex.log (1-x) * (1-z-1) =
      -Complex.log x + (Complex.log x - Complex.log (1-x))*z by ring,
    Complex.exp_add,Complex.exp_neg,Complex.exp_log h0,Complex.ofReal_sub,
    ← Complex.ofReal_log hx.1.le,← Complex.ofReal_one,← Complex.ofReal_sub,
    ← Complex.ofReal_log (sub_nonneg.mpr hx.2.le)]
  field_simp

theorem betaFn_ratio {a : ℝ} (ha : 0 < a) (w t : ℝ) :
    (a * logRatio a t * (1-logRatio a t)) •
      betaFn (1/2 + ((w/a : ℝ) : ℂ) * Complex.I) (logRatio a t) =
    ((a * (2*Real.cosh (a*t/2))⁻¹ : ℝ) : ℂ) *
      Complex.exp (Complex.I * t * w) := by
  rw [Complex.real_smul, mul_assoc a,Complex.ofReal_mul,mul_assoc,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, betaFn_eq _ (ratio_mem a t),
    ratio_logs,show ((a*t : ℝ) : ℂ) * (1/2 + ((w/a : ℝ) : ℂ) * Complex.I) =
      ((a*t/2 : ℝ) : ℂ) + Complex.I*t*w by
        have h0 := Complex.ofReal_ne_zero.mpr ha.ne'
        push_cast; field_simp,
    Complex.exp_add,← Complex.ofReal_exp,← ratio_cosh]
  push_cast
  ring


theorem betaFn_integral {a : ℝ} (ha : 0 < a) (w : ℝ) :
    (∫ t : ℝ, ((a * (2 * Real.cosh (a*t/2))⁻¹ : ℝ) : ℂ) *
      Complex.exp (Complex.I * t * w)) =
      (Real.pi : ℂ) / (Real.cosh (Real.pi * (w/a)) : ℂ) := by
  let z := (1/2 : ℂ) + ((w/a : ℝ) : ℂ)*Complex.I
  have hs : 0 < z.re := by simp [z]
  have ht : 0 < (1-z).re := by simp [z]; norm_num
  have he := Complex.Gamma_mul_Gamma_eq_betaIntegral hs ht
  rw [show z + (1-z) = 1 by ring,Complex.Gamma_one,one_mul,Complex.Gamma_mul_Gamma_one_sub,
    show (Real.pi:ℂ)*z = ((Real.pi * (w/a) : ℝ) : ℂ) * Complex.I + Real.pi/2 by
      unfold z; push_cast; ring,
    Complex.sin_add_pi_div_two,Complex.cos_mul_I,← Complex.ofReal_cosh] at he
  rw [he,Complex.betaIntegral,intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo,← ratio_image ha]
  change _ = ∫ x in logRatio a '' univ, betaFn z x
  rw [integral_image_eq_integral_deriv_smul_of_monotoneOn MeasurableSet.univ
    (fun x _ => (ratio_diff a x).hasDerivWithinAt) ((ratio_mono ha).monotoneOn univ),setIntegral_univ]
  exact integral_congr_ae (Eventually.of_forall fun t => (betaFn_ratio ha w t).symm)

theorem sech (β : ℝ) (hb : 0 < β) (w : ℝ) :
    (∫ t : ℝ, (kernel β t : ℂ) * Complex.exp (Complex.I*t*w)) =
      ((2*Real.cosh (β*w/4) : ℝ) : ℂ)⁻¹ := by
  have hpi := Real.pi_pos
  let a := 4*Real.pi/β
  have ha : 0 < a := by unfold a; positivity
  have he := betaFn_integral ha w
  have h0 (t : ℝ) : a * (2 * Real.cosh (a*t/2))⁻¹ = 2*Real.pi * kernel β t := by
    rw [show a*t/2 = 2*Real.pi*t/β by unfold a;ring,kernel]
    unfold a
    have hi := Real.cosh_pos (2*Real.pi*t/β)
    field_simp
    norm_num
  simp_rw [h0, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_assoc (2:ℂ), mul_assoc (Real.pi:ℂ)] at he
  rw [integral_const_mul, integral_const_mul, show Real.pi * (w/a) = β*w/4 by
    unfold a; field_simp] at he
  have hp := Complex.ofReal_ne_zero.mpr hpi.ne'
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) hp)
  rw [mul_assoc, he,Complex.ofReal_mul]
  push_cast
  ring

theorem kernel_int (β : ℝ) (hb : 0 < β) : Integrable (kernel β) := by
  have hz : (∫ t : ℝ, (kernel β t : ℂ)) = (2:ℂ)⁻¹ := by simpa using sech β hb 0
  by_contra hn
  rw [integral_complex_ofReal (f := kernel β), integral_undef hn] at hz
  norm_num at hz

end TwoD.A
