import StatementsD
import LaneA.Stationary
import Mathlib.Analysis.Calculus.ContDiff.Deriv

noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Classical
namespace TwoD.D

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {S : Type} [Fintype S] [DecidableEq S] {e : Sites S}
set_option linter.unusedSectionVars false

def homogeneous (A : SuperC ι) : Propagator ι :=
  fun v u => NormedSpace.exp ((v-u) • A)

variable {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]

theorem smooth_flow (A : E) :
    ContDiff ℝ 1 (fun t : ℝ => NormedSpace.exp (t • A)) := by
  have hd := differentiable_exp_smul_const ℝ A
  refine contDiff_one_iff_deriv.mpr ⟨hd, ?_⟩
  have he : deriv (fun t : ℝ => NormedSpace.exp (t • A)) =
      fun t => NormedSpace.exp (t • A) * A :=
    funext fun t => (hasDerivAt_exp_smul_const A t).deriv
  rw [he]
  exact hd.continuous.mul continuous_const

theorem forward_exp (A : E) (u t : ℝ) :
    HasDerivAt (fun v : ℝ => NormedSpace.exp ((v-u) • A)) (A * NormedSpace.exp ((t-u) • A)) t := by
  simpa only [Function.comp_def, one_smul] using
    (hasDerivAt_exp_smul_const' A (t-u)).scomp t ((hasDerivAt_id' t).sub_const u)

theorem backward_exp (A : E) (v t : ℝ) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp ((v-u) • A)) (-(NormedSpace.exp ((v-t) • A) * A)) t := by
  simpa only [Function.comp_def, neg_smul, one_smul] using
    (hasDerivAt_exp_smul_const A (v-t)).scomp t ((hasDerivAt_id' t).const_sub v)

theorem evolves_const {L : Op ι → Op ι} {A : SuperC ι} (h : TraceDual L A) :
    Evolves (fun _ => L) (homogeneous A) := by
  refine ⟨fun u _ => ?_, fun u v _ _ => ?_, fun u v _ _ => ?_,
    fun u v _ _ => ae_of_all _ fun t => ⟨A,h,?_⟩, fun u v _ _ => ae_of_all _ fun t => ⟨A,h,?_⟩⟩
  · rw [homogeneous, sub_self, show (0:ℝ) • A = 0 from zero_smul ℝ A, NormedSpace.exp_zero]
  · exact ((smooth_flow A).comp (contDiff_id.sub contDiff_const)).contDiffOn.absolutelyContinuousOnInterval
  · exact ((smooth_flow A).comp (contDiff_const.sub contDiff_id)).contDiffOn.absolutelyContinuousOnInterval
  · exact forward_exp A u t
  · exact backward_exp A v t

def zeroBath (a β : ℝ) (ha : 0 < a) (l : Letters e) : SuperC (Config e) :=
  LinearMap.toContinuousLinearMap
    { toFun := refGen (.linewidth a ha) β 0 l
      map_add' := by
        intro X Y
        simp only [ref_zero, dissipator_add, Finset.sum_add_distrib]
      map_smul' := by
        intro r X
        simp only [ref_zero, dissipator, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add,
          RingHom.id_apply, Finset.smul_sum]
        simp only [smul_comm r ((2:ℂ)⁻¹)] }

theorem idRotation_apply (H X : Op ι) : rotMap (idRotation H) X = X := by
  change NormedSpace.exp ((Complex.I * (0 : ℝ)) • H) * X *
    NormedSpace.exp ((-(Complex.I * (0 : ℝ))) • H) = X
  simp [NormedSpace.exp_zero]

theorem zero_averaged (a β : ℝ) (ha : 0 < a) (F : Tests e) :
    Averaged (.linewidth a ha) 1 β 0 (fun _ => refGen (.linewidth a ha) β 0 (orthList F))
      (homogeneous (zeroBath a β ha (orthList F))) (fun _ => Measure.dirac (idRotation 0)) := by
  let l := orthList F
  have h : TraceDual (refGen (.linewidth a ha) β 0 l) (zeroBath a β ha l) :=
    line_dual a β ha l
  refine ⟨evolves_const h, ae_of_all _ fun _ => line_markov a β ha l,
    ae_of_all _ fun _ => A.stationary_test isHermitian_zero
      (line_floor a β ha l), fun _ _ => inferInstance, fun _ _ => aemeasurable_const,
    F, ae_of_all _ fun _ X => ?_⟩
  rw [integral_dirac, idRotation_apply, one_mul]
  exact le_rfl

theorem nonvacuityD : NonvacuityD_statement := by
  intro d₀ L hd hL β a _ ha
  let x : Torus L := (⟨0,hL⟩,⟨0,hL⟩)
  let e := singleQubit x
  let F := standardTests e
  let u : Bit ≃ Config e := (Fintype.equivFinOfCardEq (single_card x)).symm
  let P := homogeneous (zeroBath a β ha (orthList F))
  refine ⟨e, emptyTerms e, F, P, changeBasis u, changeBasis u.symm,
    ?_, empty_energy e, ?_, ?_⟩
  · refine ⟨fun i => ⟨(single_dim x i).trans hd, ?_⟩, fun j => Fin.elim0 j⟩
    simp [incidence, emptyTerms]
  · rw [empty_energy]
    exact zero_averaged a β ha F
  · dsimp only [P]
    rw [(zero_averaged a β ha F).evolves.initial 0 le_rfl]
    exact exact_score u

end TwoD.D
