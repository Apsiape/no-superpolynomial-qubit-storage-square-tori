import Foundation.Zero
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

/-- Trace testing is a continuous real-linear map on the finite matrix space. -/
def traceAt (X : Op ι) : Op ι →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun ρ => trace (ρ * X)
    map_add' := by intro A B; rw [add_mul, trace_add]
    map_smul' := by intro r A; rw [smul_mul_assoc, trace_smul]; rfl }

def fixedFlow (A : Op ι →L[ℝ] Op ι) : Path ι :=
  fun t ρ => NormedSpace.exp (t • A) ρ

theorem fixedFlow_deriv (A : Op ι →L[ℝ] Op ι) (ρ : Op ι) (t : ℝ) :
    HasDerivAt (fun u => fixedFlow A u ρ) (A (fixedFlow A t ρ)) t := by
  have h := (hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t ρ)
  simpa only [fixedFlow, map_zero, add_zero, mul_apply_eq_comp] using h

theorem fixed_evolution (L A : Op ι →L[ℝ] Op ι)
    (h : ∀ ρ X, trace (A ρ * X) = trace (ρ * L X)) :
    Evolution (fun _ => L) (fixedFlow A) := by
  refine ⟨?_, ?_, ⟨‖L‖, fun _ _ X => L.le_opNorm X⟩, ?_⟩
  · funext ρ
    unfold fixedFlow
    have h0 : (0:ℝ) • A = 0 := zero_smul ℝ A
    rw [h0, NormedSpace.exp_zero]
    rfl
  · intro ρ
    exact (continuous_iff_continuousAt.mpr fun t => (fixedFlow_deriv A ρ t).continuousAt).continuousOn
  · intro b _
    refine ⟨∅, fun t _ _ => ⟨fun _ => continuousAt_const, ?_⟩⟩
    intro ρ X
    have ht := (hasDerivAt_const t (traceAt X)).clm_apply (fixedFlow_deriv A ρ t)
    rw [← h]
    simp only [_root_.zero_apply, zero_add] at ht
    exact ht

theorem dissipator_add (J X Y : Op ι) :
    dissipator J (X+Y) = dissipator J X + dissipator J Y := by
  simp only [dissipator, mul_add, add_mul, smul_add]
  abel

theorem dissipator_scale (J X : Op ι) (r : ℝ) :
    dissipator J (r • X) = r • dissipator J X := by
  simp only [dissipator, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add]
  rw [smul_comm r ((2:ℂ)⁻¹), smul_comm r ((2:ℂ)⁻¹)]

theorem dissipator_dual (J X Y : Op ι) (h : J.IsHermitian) :
    trace (dissipator J X * Y) = trace (X * dissipator J Y) := by
  simp only [dissipator, h.eq, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    trace_sub, trace_smul, add_mul, mul_add, trace_add, ← mul_assoc]
  rw [trace_mul_cycle (X*J) Y J, trace_mul_cycle (X*Y) J J,
    ← mul_assoc J X Y, trace_mul_cycle (J*X) Y J]
  simp only [mul_assoc, add_comm]

def lineCLM (a β : ℝ) (ha : 0 < a) (l : Letters d) : Alg d →L[ℝ] Alg d :=
  LinearMap.toContinuousLinearMap
    { toFun := refGen (.linewidth a ha) β 0 l
      map_add' := by
        intro X Y
        simp only [ref_zero, dissipator_add, Finset.sum_add_distrib]
      map_smul' := by
        intro r X
        simp only [ref_zero, dissipator_scale, RingHom.id_apply, Finset.smul_sum] }

theorem line_dual (a β : ℝ) (ha : 0 < a) (l : Letters d) (ρ X : Alg d) :
    trace (lineCLM a β ha l ρ * X) = trace (ρ * lineCLM a β ha l X) := by
  change trace (refGen _ _ _ _ _ * _) = trace (_ * refGen _ _ _ _ _)
  simp only [ref_zero, Matrix.sum_mul, Matrix.mul_sum, trace_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ =>
    dissipator_dual _ _ _ (site_hermitian x _ (l.herm x j))

theorem line_evolution (a β : ℝ) (ha : 0 < a) (l : Letters d) :
    Evolution (fun _ => refGen (.linewidth a ha) β 0 l) (fixedFlow (lineCLM a β ha l)) :=
  fixed_evolution (lineCLM a β ha l) _ (line_dual a β ha l)

theorem line_contact (a β : ℝ) (ha : 0 < a) (l : Letters d) (hf : Frame 1 l) :
    Contact (lineFloor a ha) β (0 : Alg d) (fixedFlow (lineCLM a β ha l)) :=
  ⟨l, _, hf, fun _ _ => line_floor a β ha l, line_evolution a β ha l⟩

end TwoD
