import Interfaces
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.A
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000


open scoped ENNReal
open Real

def obsMeasure : Convention → Measure ℝ
  | .linewidth .. => ENNReal.ofReal ((2:ℝ)⁻¹) • volume.restrict (Icc (-1:ℝ) 1)
  | .frequency .. => volume

theorem average_eq (c : Convention) (f : ℝ → Op ι) :
    average c f = ∫ z, f z ∂obsMeasure c := by
  cases c with
  | linewidth a h => simp [average,obsMeasure,integral_smul_measure]
  | frequency => rfl

theorem realAvg_eq (c : Convention) (f : ℝ → ℝ) :
    realAvg c f = ∫ z, f z ∂obsMeasure c := by
  cases c with
  | linewidth a h =>
    simp [realAvg,obsMeasure,integral_smul_measure,div_eq_mul_inv,mul_comm]
  | frequency => rfl

def reflectFreq (β : ℝ) : Convention → ℝ → ℝ
  | .linewidth .. => id
  | .frequency s .. => fun t => -(β*s^2) - t

def phase : Convention → ℂ
  | .linewidth .. => 1
  | .frequency _ _ c .. => c / star c

theorem phase_norm (c : Convention) : ‖phase c‖ = 1 := by
  cases c with
  | linewidth => simp [phase]
  | frequency s hs d hd p => simp [phase,hd]

theorem reflect_invol (β : ℝ) (c : Convention) : Function.Involutive (reflectFreq β c) := by
  intro t
  cases c <;> simp [reflectFreq]

theorem reflect_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β : ℝ) (c : Convention) (f : ℝ → E) :
    (∫ z, f (reflectFreq β c z) ∂obsMeasure c) = ∫ z, f z ∂obsMeasure c := by
  cases c with
  | linewidth => rfl
  | frequency s hs d hd p => exact integral_sub_left_eq_self f volume _

theorem gamma_pos (β s t : ℝ) (p : Profile) : 0 < gamma β s t p := by
  cases p <;> simp only [gamma] <;> positivity

theorem gamma_cont (β s : ℝ) (p : Profile) : Continuous fun t => gamma β s t p := by
  cases p with
  | cutoff => simp only [gamma]; fun_prop
  | gaussian w c hw hc =>
    have h0 : 2*w^2 ≠ 0 := by positivity
    simp only [gamma]; fun_prop

theorem gamma_bound {β : ℝ} (hb : 0 < β) (s : ℝ) (p : Profile) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, gamma β s t p ≤ C := by
  cases p with
  | cutoff =>
    refine ⟨1,one_pos,fun t => Real.exp_le_one_iff.mpr ?_⟩
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_max_right ..)
  | gaussian w c hw hc =>
    refine ⟨c,hc,fun t => mul_le_of_le_one_right hc.le (Real.exp_le_one_iff.mpr ?_)⟩
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

theorem gamma_flip (β s t : ℝ) (p : Profile) :
    gamma β s (-(β*s^2)-t) p = gamma β s t p * exp (β*(t+β*s^2/2)) := by
  cases p with
  | cutoff =>
    simp only [gamma,← Real.exp_add]
    congr 1
    rw [show -(β*s^2)-t+β*s^2/2 = -(t+β*s^2/2) by ring]
    rcases le_total 0 (t+β*s^2/2) with h|h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
  | gaussian w c hw hc =>
    simp only [gamma,mul_assoc,← Real.exp_add]
    congr 2
    field_simp
    ring

theorem sqrt_gamma_flip (β s t : ℝ) (p : Profile) :
    √(gamma β s (-(β*s^2)-t) p) = √(gamma β s t p) * exp (β*(t+β*s^2/2)/2) := by
  rw [gamma_flip,Real.sqrt_mul (gamma_pos ..).le]
  congr 1
  rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le,pow_two (Real.exp _),← Real.exp_add,add_halves]

def tilted (β t w : ℝ) (c : Convention) := (Real.exp (β*w/4) : ℂ) * multiplier β t w c

theorem tilted_line (β t w a : ℝ) (ha : 0 < a) :
    tilted β t w (.linewidth a ha) = Complex.exp (-a * (w:ℂ)^2 + Complex.I * t * w) := by
  rw [tilted,multiplier,Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem tilted_freq (β t w s : ℝ) (hs : 0 < s) (d : ℂ) (hd : d ≠ 0) (p : Profile) :
    tilted β t w (.frequency s hs d hd p) =
      d * ↑(√(gamma β s t p)) * (Real.exp (β*w/4 + -((w-t)^2)/(4*s^2)) : ℂ) := by
  rw [tilted,multiplier,Real.exp_add,Complex.ofReal_mul]; ring

theorem tilted_flip (β t w : ℝ) (c : Convention) :
    tilted β (reflectFreq β c t) (-w) c = phase c * star (tilted β t w c) := by
  cases c with
  | linewidth a ha =>
    rw [tilted_line,tilted_line,phase,one_mul,Complex.star_def,← Complex.exp_conj]
    simp [reflectFreq]
  | frequency s hs d hd p =>
    rw [reflectFreq,tilted_freq,tilted_freq,phase,sqrt_gamma_flip,Complex.ofReal_mul,
      star_mul,star_mul,Complex.star_def,
      Complex.conj_ofReal,Complex.conj_ofReal]
    have he : β*(t+β*s^2/2)/2 + (β*(-w)/4 + -((-w-(-(β*s^2)-t))^2)/(4*s^2)) =
        β*w/4 + -((w-t)^2)/(4*s^2) := by field_simp; ring
    rw [← he, Real.exp_add (β*(t+β*s^2/2)/2),Complex.ofReal_mul]
    have h0 : star d ≠ 0 := star_ne_zero.mpr hd
    simp only [Complex.star_def] at *
    field_simp


theorem tilted_cov (β t w v : ℝ) (c : Convention) :
    star (tilted β (reflectFreq β c t) (-w) c) * tilted β (reflectFreq β c t) (-v) c =
      tilted β t w c * star (tilted β t v c) := by
  rw [tilted_flip,tilted_flip,star_mul,star_star]
  have h : star (phase c) * phase c = 1 := by
    rw [Complex.star_def, Complex.conj_mul', phase_norm]; norm_num
  calc
    _ = star (phase c) * phase c * (tilted β t w c * star (tilted β t v c)) := by ring
    _ = _ := by rw [h,one_mul]

theorem filters (c : Convention) (β : ℝ) (_ : 0 < β) (w v : ℝ) :
    let f := fun t x => (Real.exp (β*x/4) : ℂ) * multiplier β t x c
    average c (fun t => (f t w * star (f t v)) • (1 : Op Unit)) =
    average c (fun t => (star (f t (-w)) * f t (-v)) • (1 : Op Unit)) := by
  intro f
  rw [average_eq,average_eq,← reflect_integral β c (fun t =>
    (star (f t (-w)) * f t (-v)) • (1 : Op Unit))]
  exact integral_congr_ae (Eventually.of_forall fun z => by
    change _ = (star (tilted β _ _ c) * tilted β _ _ c) • _
    rw [tilted_cov];rfl)

theorem multiplier_cont (β w : ℝ) (c : Convention) : Continuous fun t => multiplier β t w c := by
  cases c with
  | linewidth => simp only [multiplier]; fun_prop
  | frequency s hs d hd p =>
    have hg := gamma_cont β s p
    have h0 : 4*s^2 ≠ 0 := by positivity
    simp only [multiplier]
    fun_prop

theorem multiplier_L2 {β : ℝ} (hb : 0 < β) (w : ℝ) (c : Convention) :
    Integrable (fun t => ‖multiplier β t w c‖ ^ 2) (obsMeasure c) := by
  cases c with
  | linewidth a ha =>
    exact ((multiplier_cont β w (.linewidth a ha)).norm.pow 2).continuousOn.integrableOn_Icc.smul_measure
      ENNReal.ofReal_ne_top
  | frequency s hs d hd p =>
    obtain ⟨C,hc,hg⟩ := gamma_bound hb s p
    have hp : 0 < 2 / (4*s^2) := by positivity
    have hi := ((integrable_exp_neg_mul_sq hp).comp_sub_left w).const_mul (‖d‖^2*C)
    apply hi.mono' (((multiplier_cont β w (.frequency s hs d hd p)).norm.pow 2).aestronglyMeasurable)
    refine Eventually.of_forall fun t => ?_
    simp only [Pi.pow_apply,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (‖multiplier β t w (.frequency s hs d hd p)‖))]
    simp only [multiplier,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
      Real.sq_sqrt (gamma_pos ..).le,← Real.exp_nat_mul]
    rw [show (2:ℕ) * (-((w-t)^2)/(4*s^2)) = -(2/(4*s^2))*(w-t)^2 by push_cast;ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hg t) (sq_nonneg _)) (Real.exp_pos _).le

end TwoD.A
