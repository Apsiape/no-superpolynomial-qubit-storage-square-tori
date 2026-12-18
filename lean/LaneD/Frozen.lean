import LaneD.Edges
import LaneD.Dissipation
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

open TwoD.A TwoD.B

theorem markov_amp (κ : Type) [Fintype κ] [DecidableEq κ] {L : Op ι → Op ι}
    (hl : Markov L) : Markov (amplify (τ := κ) L) := by
  obtain ⟨K,hK,n,J,hJ⟩ := hl
  refine ⟨liftR κ K,lift_herm hK,n,fun i => liftR κ (J i),fun X => block_ext fun a b => ?_⟩
  have ha (U W : Op (ι × κ)) : block (U+W) a b = block U a b + block W a b := rfl
  have hs (U W : Op (ι × κ)) : block (U-W) a b = block U a b - block W a b := rfl
  have hc (r : ℂ) (U : Op (ι × κ)) : block (r • U) a b = r • block U a b := rfl
  simp only [block_amplify,hJ,ha,hs,hc,block_sum_aux,bracket,dissipator,← lift_adj,
    ← lift_mul]
  simp only [liftR,block_left,block_right]

theorem stationary_amp (κ : Type) [Fintype κ] [DecidableEq κ] {L : Op ι → Op ι}
    {A : SuperC ι} (hd : TraceDual L A) {β : ℝ} {H : Op ι} (hs : GibbsStationary β H L) :
    GibbsStationary 1 (liftR κ (β • H)) (amplify L) := by
  have ha : A (gibbs β H) = 0 :=
    trace_sep _ _ fun X => by rw [hd,hs,zero_mul,trace_zero]
  intro X
  rw [← thermalJoint_eq,← amplify_dual hd]
  change trace (((ampMap κ A).restrictScalars ℝ (thermalJoint κ β H)) * X) = _
  rw [thermalJoint,map_smul]
  change trace (((Fintype.card κ:ℝ)⁻¹ • amplify A (liftR κ (gibbs β H))) * X) = _
  rw [amp_lift,ha,liftR,zero_kronecker,smul_zero,zero_mul,trace_zero]

def instant (A : SuperC ι) (t : ℝ) := NormedSpace.exp (t • A)

theorem instant_zero (A : SuperC ι) : instant A 0 = 1 := by
  rw [instant,show (0:ℝ) • A = 0 from zero_smul ℝ A,NormedSpace.exp_zero]

theorem instant_channel {L : Op ι → Op ι} {A : SuperC ι} {H : Op ι} {β : ℝ}
    (hm : Markov L) (hd : TraceDual L A) (hs : GibbsStationary β H L)
    {t : ℝ} (ht : 0 ≤ t) :
    (∃ E : Channel ι ι, E.act = ⇑(instant A t)) ∧
    instant A t (gibbs β H) = gibbs β H := by
  have he := evolves_const hd
  have h := channel he (ae_of_all _ fun _ => hm) le_rfl ht
  have h' := stationary he (ae_of_all _ fun _ => hs) le_rfl ht
  simpa only [homogeneous,sub_zero,instant] using And.intro h h'

theorem instant_trace (A : SuperC ι) (X Y : Op ι) :
    HasDerivAt (fun t => mass (instant A t X * Y)) (mass (A X * Y)) 0 := by
  let l := Complex.reCLM.comp (traceAt Y)
  have hd : HasDerivAt (instant A) A 0 := by
    simpa only [zero_smul,NormedSpace.exp_zero,one_mul] using!
      hasDerivAt_exp_smul_const A (0:ℝ)
  let f : SuperC ι →L[ℝ] Op ι := LinearMap.toContinuousLinearMap {
    toFun := fun T => T X
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have h := apply_derivative (F := SuperC ι) (G := ℝ) (l.comp f) hd
  exact h

theorem finite_harnack {τ ρ : Op ι} (hτ : τ.PosDef) (hp : ρ.PosDef) (ht : trace ρ = 1)
    {T : SuperC ι} {E : Channel ι ι} (hE : E.act = ⇑T) (hs : T τ = τ)
    (y : ℝ) :
    let z := 1/2 + (y:ℂ)*Complex.I
    1 - mass (T (testWeight τ ρ z) * kmsTest τ ρ z) ≤
      2 * Real.cosh (Real.pi*y) / Real.pi *
        (mass (ρ * (CFC.log ρ - CFC.log τ)) - mass (T ρ * (CFC.log ρ - CFC.log τ))) := by
  have htp (X : Op ι) : trace (T X) = trace X := by rw [← hE,channel_tp]
  have h0 : response τ ρ T 0 = 1 := by rw [response,weight_zero τ hp,test_zero,mul_one,htp,ht]
  have h := harnack (slab_response (l := 0) (u := 1) τ ρ T).1.differentiableOn
    (fun z a b => (Complex.re_le_norm _).trans (response_bound hτ hp ht hE hs z ⟨a.le,b.le⟩))
    h0 (response_deriv τ hp htp) y
  rw [sub_mul,trace_sub,Complex.sub_re,neg_sub] at h
  exact h

/-- The derivative in frozen evolution time converts the scalar Harnack
estimate into a noncommutative production estimate. -/
theorem generator_harnack [Nonempty ι] {H : Op ι} (hh : H.IsHermitian)
    {β : ℝ} {L : Op ι → Op ι} {A : SuperC ι}
    (hm : Markov L) (hd : TraceDual L A) (hs : GibbsStationary β H L)
    {ρ : Op ι} (hp : ρ.PosDef) (ht : trace ρ = 1) (y : ℝ) :
    let τ := gibbs β H
    let X := kmsTest τ ρ (1/2 + (y:ℂ)*Complex.I);
    -(kms (G β H) X (L X)).re ≤
      2 * Real.cosh (Real.pi*y) / Real.pi * production τ ρ L := by
  intro τ X
  let z := 1/2 + (y:ℂ)*Complex.I
  let B := testWeight τ ρ z
  let D := CFC.log ρ - CFC.log τ
  let c := 2 * Real.cosh (Real.pi*y) / Real.pi
  have h0 : mass (B * X) = 1 := by
    rw [mass,weight_identity τ hp,ht,Complex.one_re]
  have h := right_order ((instant_trace A B X).const_sub 1)
    (((instant_trace A ρ D).const_sub (mass (ρ*D))).const_mul c)
    (by simp [instant_zero,h0]) (fun t ht' _ => by
      obtain ⟨⟨E,hE⟩,hs'⟩ := instant_channel hm hd hs ht'.le
      exact finite_harnack (gibbs_pd hh β) hp ht hE hs' y)
  have he : B = G β H * Xᴴ * G β H := by
    unfold B
    rw [mid_weight τ ρ (by simp [z]),show powM τ (1/2) = G β H from powM_gibbs hh β]
  rw [mass,mass,hd,hd,he] at h
  exact h

end TwoD.D
