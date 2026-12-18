import LaneB.Trace
import LaneB.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open NormedSpace

theorem matrix_exp_cont : Continuous (exp : Op ι → Op ι) :=
  continuous_iff_continuousAt.mpr fun x => (exp_analytic (𝕂 := ℝ) x).continuousAt

def bridge (A D B : Op ι) (s : ℝ) : Op ι := exp ((1-s) • A) * B * exp (s • D)

theorem bridge_cont (A D B : Op ι) : Continuous (bridge A D B) := by
  unfold bridge
  exact ((matrix_exp_cont.comp ((continuous_const.sub continuous_id').smul continuous_const)).mul
    continuous_const).mul (matrix_exp_cont.comp (continuous_id'.smul continuous_const))

theorem bridge_deriv (A D : Op ι) (s : ℝ) :
    HasDerivAt (fun t : ℝ => exp ((1-t) • A) * exp (t • D)) (bridge A D (D-A) s) s := by
  have hl := (hasDerivAt_exp_smul_const A (1-s)).scomp s ((hasDerivAt_id' s).const_sub 1)
  have hr := hasDerivAt_exp_smul_const' D s
  convert! hl.mul hr using 1
  simp only [bridge,Function.comp_apply,neg_one_smul,neg_mul,mul_sub,sub_mul,mul_assoc]
  abel

theorem exp_difference (A D : Op ι) :
    exp D - exp A = ∫ s : ℝ in 0..1, bridge A D (D-A) s := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => bridge_deriv A D s)
    ((bridge_cont A D (D-A)).intervalIntegrable 0 1)
  simpa [exp_zero] using h.symm

theorem exp_slope (A B : Op ι) (t : ℝ) (ht : t ≠ 0) :
    t⁻¹ • (exp (A+t • B) - exp A) = ∫ s : ℝ in 0..1, bridge A (A+t • B) B s := by
  rw [exp_difference,← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro s _
  simp [bridge, smul_smul, ht]

def duhamel (A B : Op ι) := ∫ s : ℝ in 0..1, bridge A A B s

theorem exp_deriv (A B : Op ι) (x : ℝ) :
    HasDerivAt (fun t : ℝ => exp (A+t • B)) (duhamel (A+x • B) B) x := by
  let C := A+x • B
  let g := fun t : ℝ => ∫ s : ℝ in 0..1, bridge C (C+t • B) B s
  have hg : Continuous g := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t => bridge C (C+t • B) B)
    unfold Function.uncurry bridge
    apply Continuous.mul
    · exact (matrix_exp_cont.comp (by fun_prop)).mul continuous_const
    · exact matrix_exp_cont.comp (by fun_prop)
  have h0 : g 0 = duhamel C B := by simp [g,duhamel]
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  change Tendsto _ _ (𝓝 (duhamel C B))
  rw [← h0]
  refine (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [add_smul,← add_assoc,exp_slope _ _ t ht]

def traceL (ι : Type) [Fintype ι] [DecidableEq ι] : Op ι →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.traceLinearMap ι ℝ ℂ)

theorem trace_bridge (A B : Op ι) (s : ℝ) : trace (bridge A A B s) = trace (B * exp A) := by
  have he : exp (s • A) * exp ((1-s) • A) = exp A := by
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left _).smul_right _),
      ← add_smul,add_sub_cancel,one_smul]
  rw [bridge,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc,he]

theorem trace_duhamel (A B : Op ι) : trace (duhamel A B) = trace (B * exp A) := by
  change traceL ι (∫ s : ℝ in 0..1, bridge A A B s) = _
  rw [← (traceL ι).intervalIntegral_comp_comm ((bridge_cont A A B).intervalIntegrable _ _)]
  change (∫ s : ℝ in 0..1, trace (bridge A A B s)) = _
  simp [trace_bridge]

theorem trace_exp_deriv (A B : Op ι) (x : ℝ) :
    HasDerivAt (fun t : ℝ => trace (exp (A+t • B))) (trace (B * exp (A+x • B))) x := by
  rw [← trace_duhamel]
  exact (traceL ι).hasFDerivAt.comp_hasDerivAt x (exp_deriv A B x)

theorem trace_exp_zero (A B : Op ι) :
    HasDerivAt (fun t : ℝ => trace (exp (A+t • B))) (trace (B * exp A)) 0 := by
  simpa using trace_exp_deriv A B 0

end TwoD.B
