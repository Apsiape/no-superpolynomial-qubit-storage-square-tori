import LaneB.CutTail
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


def farMass (t : ℝ) := Real.exp 8 / normalizer * Real.exp (-(1/32)*t^2)
def tailMass := ∫ t : ℝ, farMass t
def nearMass (y : ℝ) := ∫ t : ℝ, ‖lineK y t‖ * |t|
def perTailRate (T : ℝ) := Real.exp (-Real.exp T / 8)

theorem farMass_int : Integrable farMass :=
  (integrable_exp_neg_mul_sq (b := 1/32) (by norm_num)).const_mul _

theorem farMass_nn (t : ℝ) : 0 ≤ farMass t := by
  have := normalizer_pos
  unfold farMass
  positivity

theorem kernel_outer {y T t : ℝ} (hy : |y| ≤ 1/2) (ht : T ≤ |t|) :
    ‖lineK y t‖ * |t| ≤ perTailRate T * farMass t := by
  have hc : Real.exp T ≤ 2*Real.cosh t := by
    apply (Real.exp_le_exp.mpr ht).trans
    have hh : Real.cosh |t| = Real.cosh t := by
      rcases le_total 0 t with h|h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h,Real.cosh_neg]
    rw [← hh,Real.cosh_eq]
    linarith [Real.exp_pos (-|t|)]
  have hp := (mul_le_mul_of_nonneg_left (cos_lower hy) (Real.cosh_pos t).le)
  have hd := normalizer_pos
  rw [lineK,cutKernel_norm,farMass,perTailRate]
  apply (mul_le_mul_of_nonneg_left (show |t| ≤ Real.exp |t| by
    linarith [Real.add_one_le_exp |t|]) (by positivity : 0 ≤ Real.exp (-(Real.cosh t * Real.cos y)) / normalizer)).trans
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← mul_div_assoc,← Real.exp_add,← Real.exp_add,← Real.exp_add]
  apply div_le_div_of_nonneg_right _ hd.le
  rw [Real.exp_le_exp]
  nlinarith [cosh_lower t,sq_nonneg (|t|-16),sq_abs t]

theorem pulse_local {H V : Op ι} (P : Op ι →L[ℂ] Op ι) {T C : ℝ}
    (h : ∀ t : ℝ, |t| ≤ T → ‖P (evolve H V t)‖ ≤ C) (t : ℝ) (ht : |t| ≤ T) :
    ‖P (pulse H V t)‖ ≤ C * |t| := by
  have hE : Continuous (evolve H V) :=
    continuous_iff_continuousAt.mpr fun u => (evolve_deriv H V u).continuousAt
  have hg : Continuous (fun u => Complex.I • evolve H V u) := (continuous_const (y := Complex.I)).smul hE
  rw [pulse,← P.intervalIntegral_comp_comm (hg.intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) ?_).trans_eq (by rw [sub_zero])
  intro u hu
  rw [map_smul,norm_smul,Complex.norm_I,one_mul]
  apply h
  replace hu := Set.uIoc_subset_uIcc hu
  rw [Set.mem_uIcc] at hu
  rw [abs_le]
  rcases hu with hu|hu <;> constructor <;> linarith [hu.1,hu.2,le_abs_self t,neg_le_abs t]




theorem split_cut_integral {H V : Op ι} (hh : H.IsHermitian) {y : ℝ} (hy : |y| ≤ 1/2)
    (P : Op ι →L[ℂ] Op ι) {T A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : ∀ t : ℝ, |t| ≤ T → ‖P (evolve H V t)‖ ≤ A)
    (h' : ∀ t : ℝ, ‖P (evolve H V t)‖ ≤ B) :
    ‖P (cutIntegral y H V)‖ ≤ A * nearMass y + B * perTailRate T * tailMass := by
  have hi := ((first_integrable hy).const_mul A).add (farMass_int.const_mul (B*perTailRate T))
  rw [cutIntegral,← P.integral_comp_comm (pulse_integrable hh V hy),
    nearMass,tailMass,← integral_const_mul,← integral_const_mul,
    ← integral_add ((first_integrable hy).const_mul A) (farMass_int.const_mul (B*perTailRate T))]
  refine norm_integral_le_of_norm_le hi ?_
  filter_upwards with t
  rw [map_smul,norm_smul]
  rcases le_total |t| T with ht|ht
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (mul_nonneg hb (Real.exp_pos _).le) (farMass_nn t))
    rw [mul_left_comm A]
    exact mul_le_mul_of_nonneg_left (pulse_local P h t ht) (norm_nonneg _)
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    have h0 := pulse_local P (T := |t|) (fun u _ => h' u) t le_rfl
    apply (mul_le_mul_of_nonneg_left h0 (norm_nonneg _)).trans
    rw [mul_left_comm,mul_assoc B]
    exact mul_le_mul_of_nonneg_left (kernel_outer hy ht) hb


end TwoD.B
