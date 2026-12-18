import LaneD.Amplified
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {e : Sites S}
variable {H : Alg e} {β c : ℝ} {conv : Convention} {F : Tests e}
variable {μ : Measure (Rotations H)} [IsProbabilityMeasure μ]

def midZ (y : ℝ) : ℂ := 1/2 + (y:ℂ)*Complex.I

theorem midZ_re (y : ℝ) : (midZ y).re = 1/2 := by simp [midZ]

theorem midZ_cont : Continuous midZ := by unfold midZ; fun_prop

def amplifyC (κ : Type) [Fintype κ] [DecidableEq κ] : SuperC ι →L[ℂ] SuperC (ι × κ) :=
  LinearMap.toContinuousLinearMap {
    toFun := ampMap κ
    map_add' := by intros; ext1; rfl
    map_smul' := by intros; ext1; rfl }

theorem amplify_cont (κ : Type) [Fintype κ] [DecidableEq κ] {E : Type} [TopologicalSpace E]
    {f : E → SuperC ι} {g : E → Op (ι × κ)} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => amplify (f x) (g x)) :=
  ((amplifyC κ).continuous.comp hf).clm_apply hg

/-- Domination uses a fixed-size compact ball, so the auxiliary constant
does not occur in the final estimate. -/
theorem weighted_integrable {Ω V : Type} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {ν : Measure Ω} [IsFiniteMeasure ν] {X : ℝ → V} (hx : Continuous X)
    {C : ℝ} (hb : ∀ y, ‖X y‖ ≤ C) {f : V → Ω → ℝ} (hf : Continuous (Function.uncurry f)) :
    Integrable (fun p : ℝ × Ω => Real.exp (-(Real.pi+1)*|p.1|) * f (X p.1) p.2)
      (volume.prod ν) := by
  let : ProperSpace V := FiniteDimensional.proper ℂ V
  have hs := (isCompact_closedBall (0:V) C).prod (isCompact_univ (X := Ω))
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn hf.continuousOn
  have hc : Continuous (fun p : ℝ × Ω => Real.exp (-(Real.pi+1)*|p.1|) * f (X p.1) p.2) :=
    (by fun_prop : Continuous (fun p : ℝ × Ω => Real.exp (-(Real.pi+1)*|p.1|))).mul
      (hf.comp ((hx.comp continuous_fst).prodMk continuous_snd))
  apply ((tail_mass.1.mul_const |B|).comp_fst ν).mono' hc.aestronglyMeasurable
  refine Eventually.of_forall fun p => ?_
  rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
  apply mul_le_mul _ _ (norm_nonneg _) (Real.exp_pos _).le
  · exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg Real.pi_pos.le (abs_nonneg p.1)])
  · exact (hB (X p.1,p.2) ⟨Metric.mem_closedBall.mpr (by rw [dist_zero_right];exact hb _),
      mem_univ _⟩).trans (le_abs_self _)

theorem line_integrable (hh : H.IsHermitian) (hb : 0 < β) (conv : Convention) (F : Tests e)
    (τ ρ : Op (Config e × κ)) :
    Integrable (fun p : ℝ × Rotations H => Real.exp (-(Real.pi+1)*|p.1|) *
      jointForm conv β H F (amplify (rotMap p.2) (kmsTest τ ρ (midZ p.1))))
      (volume.prod μ) := by
  let := config_ne e
  let := rotations_compact hh
  let : SecondCountableTopology (Rotations H) :=
    inferInstanceAs (SecondCountableTopology ↥(closure (range (rotation H))))
  have h := slab_test (l := 0) (u := 1) τ ρ
  obtain ⟨C,_,hC⟩ := h.2
  refine weighted_integrable (X := fun y => kmsTest τ ρ (midZ y))
    (f := fun X U => jointForm conv β H F (amplify (rotMap U) X))
    (h.1.continuous.comp midZ_cont)
    (fun y => hC (midZ y) (by rw [midZ_re]; norm_num) (by rw [midZ_re]; norm_num)) ?_
  exact (jointForm_cont κ hh hb conv F).comp
    (amplify_cont κ ((rot_cont H).comp continuous_snd) continuous_fst)

theorem line_floor [Nonempty κ] (hh : H.IsHermitian) (hb : 0 < β) (hc : 0 < c)
    {M : Alg e → Alg e} {A : SuperC (Config e)}
    (hm : Markov M) (hd : TraceDual M A) (hs : GibbsStationary β H M)
    (hf : AveragedFloor conv c β H F M μ)
    {ρ : Op (Config e × κ)} (hp : ρ.PosDef) (ht : trace ρ = 1) :
    let τ := thermalJoint κ β H
    let I := production τ ρ (amplify M)
    0 ≤ I ∧ ∃ U : Rotations H,
      c * (∫ y : ℝ, Real.exp (-(Real.pi+1)*|y|) *
        jointForm conv β H F (amplify (rotMap U) (kmsTest τ ρ (midZ y)))) ≤ 4/Real.pi * I := by
  intro τ I
  let := config_ne e
  let f := fun y (U : Rotations H) =>
    jointForm conv β H F (amplify (rotMap U) (kmsTest τ ρ (midZ y)))
  have hk := lift_herm (κ := κ) (hh.smul (show IsSelfAdjoint β by simp [IsSelfAdjoint]))
  have h (y : ℝ) : c * (∫ U, f y U ∂μ) ≤ 2 * Real.cosh (Real.pi*y) / Real.pi * I := by
    apply (amplified_floor hh hb hf (kmsTest τ ρ (midZ y))).trans
    have hd' : TraceDual (amplify M) (ampMap κ A) := amplify_dual hd
    unfold I τ
    rw [thermalJoint_eq]
    exact generator_harnack hk (markov_amp κ hm) hd' (stationary_amp κ hd hs) hp ht y
  have hn : 0 ≤ I := by
    have h0 : 0 ≤ c * (∫ U, f 0 U ∂μ) :=
      mul_nonneg hc.le (integral_nonneg fun _ => jointForm_nn hh hb _ _ _)
    exact nonneg_of_mul_nonneg_right (h0.trans (h 0))
      (div_pos (mul_pos (by norm_num) (Real.cosh_pos _)) Real.pi_pos)
  exact ⟨hn,line_selection f hc hn (line_integrable hh hb conv F τ ρ) h⟩

end TwoD.D
