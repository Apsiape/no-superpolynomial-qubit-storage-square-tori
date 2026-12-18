import LaneB.CutFlow
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

def kernelCost (y v : ℝ) := ∫ t : ℝ, ‖lineK y t‖ * Real.exp ((|v|+1)*|t|)

theorem kernelCost_nn (y v : ℝ) : 0 ≤ kernelCost y v :=
  integral_nonneg fun t => by positivity

theorem pulse_bound {H V : Op ι} {C v : ℝ} (P : Op ι →L[ℂ] Op ι) (hc : 0 ≤ C)
    (h : ∀ t : ℝ, ‖P (evolve H V t)‖ ≤ C * Real.exp (v*|t|)) (t : ℝ) :
    ‖P (pulse H V t)‖ ≤ C * Real.exp ((|v|+1)*|t|) := by
  have hE : Continuous (evolve H V) :=
    continuous_iff_continuousAt.mpr fun u => (evolve_deriv H V u).continuousAt
  have hg : Continuous (fun u => Complex.I • evolve H V u) := (continuous_const (y := Complex.I)).smul hE
  rw [pulse,← P.intervalIntegral_comp_comm (hg.intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := C * Real.exp (|v| *|t|)) ?_).trans ?_
  · intro u hu
    rw [map_smul,norm_smul,Complex.norm_I,one_mul]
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

theorem cut_bound {H V : Op ι} (hh : H.IsHermitian) {y : ℝ} (hy : |y| ≤ 1/2)
    {C v : ℝ} (P : Op ι →L[ℂ] Op ι) (hc : 0 ≤ C)
    (h : ∀ t : ℝ, ‖P (evolve H V t)‖ ≤ C * Real.exp (v*|t|)) :
    ‖P (cutIntegral y H V)‖ ≤ C * kernelCost y v := by
  rw [cutIntegral,← P.integral_comp_comm (pulse_integrable hh V hy),
    kernelCost,← integral_const_mul]
  refine norm_integral_le_of_norm_le ((cutKernel_moment hy (|v|+1)).const_mul C) ?_
  filter_upwards with t
  rw [map_smul,norm_smul,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (pulse_bound P hc h t) (norm_nonneg _)

theorem cut_norm {H : Op ι} (hh : H.IsHermitian) {y : ℝ} (hy : |y| ≤ 1/2) (V : Op ι) :
    ‖cutIntegral y H V‖ ≤ ‖V‖ * kernelCost y 0 :=
  cut_bound hh hy (ContinuousLinearMap.id ℂ _) (norm_nonneg _)
    (fun t => by simp [evolve_norm hh])

end TwoD.B
