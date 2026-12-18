import LaneD.Envelope
import LaneA.Positive
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 140000

theorem dual_unique {M : Op ι → Op ι} {A B : SuperC ι} (h : TraceDual M A) (k : TraceDual M B) :
    A = B := by
  ext1 X
  exact TwoD.A.trace_sep _ _ (fun Y => (h X Y).trans (k X Y).symm)

theorem on_interval {p : ℝ → Prop} {a b : ℝ} (ha : 0 ≤ a)
    (h : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), p t) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), p t :=
  ae_mono (Measure.restrict_mono (fun _ ht => ha.trans ht.1.le) le_rfl) h

theorem trace_preserved {L : Path ι} {P : Propagator ι} (h : Evolves L P)
    (hm : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), Markov (L t))
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (ρ : Op ι) : trace (P v u ρ) = trace ρ := by
  let l : SuperC ι →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun T => trace (T ρ)
      map_add' := by intros; simp only [_root_.add_apply, trace_add]
      map_smul' := by intros; simp only [_root_.smul_apply, trace_smul, RingHom.id_apply] }
  have hc := l.lipschitzWith.comp_absolutelyContinuousOnInterval (h.forwardAC u v hu huv)
  have he : l (P u u) = l (P v u) := by
    refine ac_zero huv hc ?_
    filter_upwards [h.forward u v hu huv, on_interval hu hm] with t ht ht'
    obtain ⟨A,hA,hd⟩ := ht
    have hz : l (A * P t u) = 0 := by
      change trace (A (P t u ρ)) = 0
      simpa [TwoD.A.markov_unital ht'] using hA (P t u ρ) 1
    rw [← hz]
    exact apply_derivative (F := SuperC ι) (G := ℂ) l hd
  rw [h.initial u hu] at he
  exact he.symm

theorem stationary {L : Path ι} {P : Propagator ι} (h : Evolves L P)
    {β : ℝ} {H : Op ι}
    (hs : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), GibbsStationary β H (L t))
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : P v u (gibbs β H) = gibbs β H := by
  let ρ := gibbs β H
  let l : SuperC ι →L[ℝ] Op ι := LinearMap.toContinuousLinearMap
    { toFun := fun T => T ρ
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hc := l.lipschitzWith.comp_absolutelyContinuousOnInterval (h.backwardAC u v hu huv)
  have he : l (P v u) = l (P v v) := by
    refine ac_zero huv hc ?_
    filter_upwards [h.backward u v hu huv, on_interval hu hs] with t ht ht'
    obtain ⟨A,hA,hd⟩ := ht
    have hz : A ρ = 0 := TwoD.A.trace_sep _ _ (fun X => by rw [hA, ht' X, zero_mul, trace_zero])
    have hz' : l (-(P v t * A)) = 0 := by
      change -(P v t (A ρ)) = 0
      rw [hz,map_zero,neg_zero]
    rw [← hz']
    exact apply_derivative (F := SuperC ι) (G := Op ι) l hd
  rw [h.initial v (hu.trans huv)] at he
  exact he

set_option maxHeartbeats 200000 in
theorem compose {L : Path ι} {P : Propagator ι} (h : Evolves L P)
    {u s v : ℝ} (hu : 0 ≤ u) (hus : u ≤ s) (hsv : s ≤ v) :
    P v u = P v s * P s u := by
  have huv := hus.trans hsv
  have hss : uIcc u s ⊆ uIcc u v := by
    rw [uIcc_of_le hus,uIcc_of_le huv]; exact Icc_subset_Icc_right hsv
  have he : P v u * P u u = P v s * P s u := by
    refine constant_product (E := SuperC ι) hus ((h.backwardAC u v hu huv).mono hss)
      ((h.forwardAC u v hu huv).mono hss) ?_
    have hsub : volume.restrict (Ioo u s) ≤ volume.restrict (Ioo u v) :=
      Measure.restrict_mono (Ioo_subset_Ioo le_rfl hsv) le_rfl
    filter_upwards [ae_mono hsub (h.forward u v hu huv), ae_mono hsub (h.backward u v hu huv)]
      with t hf hb
    obtain ⟨A,hA,hd⟩ := hf
    obtain ⟨B,hB,hb⟩ := hb
    rw [dual_unique hB hA] at hb
    exact ⟨A,hb,hd⟩
  rwa [h.initial u hu, mul_one] at he

theorem frozen_evolution {M : Op ι → Op ι} {A : SuperC ι}
    (hm : Markov M) (ha : TraceDual M A) :
    Evolution (fun _ => M) (fun t => ⇑(NormedSpace.exp (t • A))) := by
  obtain ⟨K,n,J,hM⟩ := TwoD.A.markov_split hm
  let B : SuperC ι := LinearMap.toContinuousLinearMap
    { toFun := M
      map_add' := by
        intros
        simp only [hM, mul_add, add_mul, Finset.sum_add_distrib]
        abel
      map_smul' := by
        intros
        simp only [hM, mul_smul_comm, smul_mul_assoc, Finset.smul_sum, smul_add, RingHom.id_apply] }
  have hd (ρ : Op ι) (t : ℝ) : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A) ρ)
      (A (NormedSpace.exp (t • A) ρ)) t := by
    let l : SuperC ι →L[ℝ] Op ι := LinearMap.toContinuousLinearMap
      { toFun := fun T => T ρ
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    exact apply_derivative (F := SuperC ι) (G := Op ι) l (hasDerivAt_exp_smul_const' A t)
  refine ⟨?_,fun ρ => (continuous_iff_continuousAt.mpr fun t =>
    (hd ρ t).continuousAt).continuousOn,⟨‖B‖,fun _ _ X => B.le_opNorm X⟩,?_⟩
  · change ⇑(NormedSpace.exp ((0:ℝ) • A) : SuperC ι) = id
    rw [show (0:ℝ) • A = 0 from zero_smul ℝ A, NormedSpace.exp_zero]
    rfl
  · intro b _
    refine ⟨∅,fun t _ _ => ⟨fun _ => continuousAt_const, fun ρ X => ?_⟩⟩
    have he := TwoD.A.trace_deriv (hd ρ t) X
    rw [ha _ X] at he
    exact he

end TwoD.D
