import LaneD.Rotate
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

def lineCost (conv : Convention) (β : ℝ) (H : Alg e) (F : Tests e)
    (ρ : Op (Config e × κ)) :=
  ∫ y : ℝ, Real.exp (-(Real.pi+1)*|y|) *
    jointForm conv β H F (kmsTest (thermalJoint κ β H) ρ (midZ y))

theorem lineCost_int (hh : H.IsHermitian) (hb : 0 < β) (conv : Convention) (F : Tests e)
    (ρ : Op (Config e × κ)) :
    Integrable (fun y : ℝ => Real.exp (-(Real.pi+1)*|y|) *
      jointForm conv β H F (kmsTest (thermalJoint κ β H) ρ (midZ y))) := by
  let τ := thermalJoint κ β H
  have h := slab_test (l := 0) (u := 1) τ ρ
  obtain ⟨C,_,hC⟩ := h.2
  let : ProperSpace (Op (Config e × κ)) := FiniteDimensional.proper ℂ _
  have hf := jointForm_cont κ hh hb conv F
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:Op (Config e × κ)) C).exists_bound_of_continuousOn
    hf.continuousOn
  apply (tail_mass.1.mul_const |B|).mono'
    (((by fun_prop : Continuous (fun y : ℝ => Real.exp (-(Real.pi+1)*|y|))).mul
      (hf.comp (h.1.continuous.comp midZ_cont))).aestronglyMeasurable)
  refine Eventually.of_forall fun y => ?_
  simp only [Pi.mul_apply,Function.comp_apply]
  rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
  apply mul_le_mul _ _ (norm_nonneg _) (Real.exp_pos _).le
  · exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg Real.pi_pos.le (abs_nonneg y)])
  · apply (hB _ _).trans (le_abs_self _)
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hC (midZ y) (by rw [midZ_re];norm_num) (by rw [midZ_re];norm_num)

theorem rotated_line [Nonempty κ] (hh : H.IsHermitian) (hb : 0 < β) (hc : 0 < c)
    {μ : Measure (Rotations H)} [IsProbabilityMeasure μ]
    {M : Alg e → Alg e} {A : SuperC (Config e)}
    (hm : Markov M) (hd : TraceDual M A) (hs : GibbsStationary β H M)
    (hf : AveragedFloor conv c β H F M μ)
    {ρ : Op (Config e × κ)} (hp : ρ.PosDef) (ht : trace ρ = 1) :
    ∃ U : Alg e, U ∈ unitary (Alg e) ∧
      c * lineCost conv β H F (conjugateC (liftR κ U) ρ) ≤
        4/Real.pi * production (thermalJoint κ β H) ρ (amplify M) := by
  let := config_ne e
  obtain ⟨_,Q,hQ⟩ := line_floor hh hb hc hm hd hs hf hp ht
  obtain ⟨U,hu,hU⟩ := rot_unitary hh Q
  have he := thermal_stationary (κ := κ) (rot_gibbs hh β Q)
  rw [← hU,amplify_conjugate] at he
  simp only [← hU,amplify_conjugate,conj_test (lift_unitary hu) (thermal_pd hh β) hp he] at hQ
  exact ⟨U,hu,hQ⟩

/-- The input to the observation argument. The same rotation works for all
patches, all labels and the whole line of powers. -/
theorem entropy_line [Nonempty S] [Nonempty κ] {b : Bounds} {h : Interaction e}
    {M : Path (Config e)} {P : Propagator (Config e)}
    {μ : ℝ → Measure (Rotations (energy h))} {a v : ℝ}
    (hb : Bounded b β h) (hβ : 0 < β) (hc : 0 < c)
    (he : Averaged conv c β (energy h) M P μ)
    (ha : 0 ≤ a) (hav : a < v) (hd : Fintype.card κ ≤ 2 ^ Fintype.card S)
    {X : Op (Config e × κ)} (hx : IsState X) :
    ∃ (t : ℝ) (F : Tests e) (U : Alg e) (ρ : Op (Config e × κ)),
      t ∈ Ioo a v ∧ U ∈ unitary (Alg e) ∧ ρ.PosDef ∧ trace ρ = 1 ∧
      Within (2 * regWeight S) (conjugateC (liftR κ Uᴴ) ρ) (amplify (P t a) X) ∧
      lineCost conv β (energy h) F ρ ≤
        (8 * budgetCoeff b / (Real.pi*c)) * Fintype.card S / (v-a) := by
  obtain ⟨t,F,A,Y,ht,hm,hs,hA,hμ,hf,hp,hn,_,hw,hi⟩ := entropy_time hb he ha hav hd hx
  obtain ⟨U,hu,hl⟩ := rotated_line (energy_hermitian h) hβ hc hm hA hs hf hp hn
  have hU := lift_unitary (κ := κ) hu
  refine ⟨t,F,U,_,ht,hu,conj_pd hU hp,(conj_trace hU Y).trans hn,?_,?_⟩
  · rw [lift_adj,conjugateC_eval,conjugateC_eval,conjTranspose_conjTranspose]
    simp only [← mul_assoc,show (liftR κ U)ᴴ * liftR κ U = 1 from hU.1,one_mul]
    rw [mul_assoc,show (liftR κ U)ᴴ * liftR κ U = 1 from hU.1,mul_one]
    exact hw
  · apply (mul_le_mul_iff_right₀ hc).mp
    refine hl.trans ((mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq ?_)
    field_simp
    ring

end TwoD.D
