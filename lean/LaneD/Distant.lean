import LaneD.StateSplit
import LaneX.Presentation
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000
open TwoD.B

theorem distant_change {H K V : Op ι} (hk : K.IsHermitian) {C v : ℝ} (hc : 0 ≤ C)
    (hb : ∀ u : ℝ, ‖bracket (H-K) (evolve H V u)‖ ≤ C * Real.exp (v*|u|)) (t : ℝ) :
    ‖evolve H V t - evolve K V t‖ ≤ C * Real.exp ((|v|+1)*|t|) := by
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (hybrid_deriv H K V t u).hasDerivWithinAt)
    (C := C * Real.exp (|v| *|t|)) (fun u hu => show _ from by
      rw [norm_smul,Complex.norm_I,one_mul,hybrid,← evolve_bracket,evolve_norm hk]
      apply (hb u).trans
      have hout : |u| ≤ |t| := by
        rw [Set.mem_uIcc] at hu
        rw [abs_le]
        rcases hu with hu|hu <;> constructor <;> linarith [hu.1,hu.2,le_abs_self t,neg_le_abs t]
      gcongr
      exact le_abs_self _)
    (convex_uIcc 0 t) left_mem_uIcc right_mem_uIcc
  simp only [hybrid,sub_self,evolve_zero,sub_zero,Real.norm_eq_abs] at he
  apply he.trans
  rw [add_mul,one_mul,Real.exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp |t|]) (by positivity)

theorem pulse_difference {H K V : Op ι} {C v : ℝ} (hc : 0 ≤ C)
    (h : ∀ t : ℝ, ‖evolve H V t - evolve K V t‖ ≤ C * Real.exp (v*|t|)) (t : ℝ) :
    ‖pulse H V t - pulse K V t‖ ≤ C * Real.exp ((|v|+1)*|t|) := by
  have hE : Continuous (evolve H V) :=
    continuous_iff_continuousAt.mpr fun u => (evolve_deriv H V u).continuousAt
  have hg : Continuous (fun u => Complex.I • evolve H V u) := (continuous_const (y := Complex.I)).smul hE
  have hf : Continuous (fun u => Complex.I • evolve K V u) :=
    (continuous_const (y := Complex.I)).smul (continuous_iff_continuousAt.mpr fun u => (evolve_deriv K V u).continuousAt)
  rw [pulse,pulse,← intervalIntegral.integral_sub (hg.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := C * Real.exp (|v| *|t|)) ?_).trans ?_
  · intro u hu
    rw [← smul_sub,norm_smul,Complex.norm_I,one_mul]
    apply (h u).trans
    have hout : |u| ≤ |t| := by
      replace hu := Set.uIoc_subset_uIcc hu
      rw [Set.mem_uIcc] at hu
      rw [abs_le]
      rcases hu with hu|hu <;> constructor <;> linarith [hu.1,hu.2,le_abs_self t,neg_le_abs t]
    gcongr
    exact le_abs_self _
  · rw [sub_zero,add_mul,one_mul,Real.exp_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp |t|]) (by positivity)

theorem cut_difference {H K V : Op ι} (hh : H.IsHermitian) (hk : K.IsHermitian) {y : ℝ} (hy : |y| ≤ 1/2)
    {C v : ℝ} (hc : 0 ≤ C)
    (h : ∀ t : ℝ, ‖evolve H V t - evolve K V t‖ ≤ C * Real.exp (v*|t|)) :
    ‖cutIntegral y H V - cutIntegral y K V‖ ≤ C * kernelCost y v := by
  rw [cutIntegral,cutIntegral,← integral_sub (pulse_integrable hh V hy) (pulse_integrable hk V hy),
    kernelCost,← integral_const_mul]
  refine norm_integral_le_of_norm_le ((cutKernel_moment hy (|v|+1)).const_mul C) ?_
  filter_upwards with t
  rw [← smul_sub,norm_smul,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (pulse_difference hc h t) (norm_nonneg _)


end TwoD.D
