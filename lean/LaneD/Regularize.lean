import LaneD.Spectator
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

open TwoD.A TwoD.B

def mixed (r : ℝ) (τ X : Op ι) := r • τ + (1-r) • X

theorem mixed_pd {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) {τ X : Op ι}
    (hp : τ.PosDef) (hx : X.PosSemidef) :
    (mixed r τ X).PosDef ∧ r • τ ≤ mixed r τ X := by
  have h := hx.smul (sub_nonneg.mpr hr')
  exact ⟨(hp.smul hr).add_posSemidef h,le_add_of_nonneg_right h.nonneg⟩

theorem mixed_trace (r : ℝ) {τ X : Op ι} (hτ : trace τ = 1) (ht : trace X = 1) :
    trace (mixed r τ X) = 1 := by
  simp [mixed,trace_add,trace_smul,hτ,ht,Complex.real_smul]

theorem mixed_close {r : ℝ} (hr : 0 ≤ r) {τ X : Op ι}
    (hτ : IsState τ) (hx : IsState X) : Within (2*r) (mixed r τ X) X := by
  intro Z hz
  have h (Y : Op ι) (hy : IsState Y) : |mass (Y * Z)| ≤ 1 :=
    (mass_mul_abs hy.1.nonneg hz).trans_eq (by rw [mass,hy.2,Complex.one_re])
  have he : mixed r τ X - X = r • (τ-X) := by unfold mixed; module
  rw [he,smul_mul_assoc,mass_smul,abs_mul,abs_of_nonneg hr,sub_mul,
    show ∀ A B : Op ι, mass (A-B) = mass A - mass B by
      intros; simp only [mass,trace_sub,Complex.sub_re],mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    ((add_le_add (h τ hτ) (h X hx)).trans_eq (by norm_num))) hr

theorem amplify_mixed (T : SuperC ι) (r : ℝ) (τ X : Op (ι × κ))
    (ht : amplify T τ = τ) :
    amplify T (mixed r τ X) = mixed r τ (amplify T X) := by
  let f := (ampMap κ T).restrictScalars ℝ
  change f _ = mixed r τ (f X)
  change f τ = τ at ht
  rw [mixed,map_add,map_smul,map_smul,ht,mixed]

def production (τ X : Op ι) (M : Op ι → Op ι) :=
  -mass (X * M (CFC.log X - CFC.log τ))

variable {L : Path ι} {P : Propagator ι} {a b : ℝ}
variable {H : Op ι} {β : ℝ}

theorem amplified_state (h : Evolves L P)
    (hm : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), Markov (L t))
    (ha : 0 ≤ a) (hab : a ≤ b) {X : Op (ι × κ)} (hx : IsState X) :
    IsState (amplify (P b a) X) :=
  ⟨complete_positive h hm ha hab X hx.1,(amplify_trace
    (trace_preserved h hm ha hab) X).trans hx.2⟩

theorem regularized_state [Nonempty ι] [Nonempty κ] (h : Evolves L P)
    (hm : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), Markov (L t))
    (hs : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), GibbsStationary β H (L t))
    (hh : H.IsHermitian) (ha : 0 ≤ a) (hab : a ≤ b)
    {X : Op (ι × κ)} (hx : IsState X) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    let τ := thermalJoint κ β H
    let Y := amplify (P b a) (mixed r τ X)
    Y.PosDef ∧ trace Y = 1 ∧ r • τ ≤ Y ∧ Within (2*r) Y (amplify (P b a) X) := by
  intro τ
  have hτ : amplify (P b a) τ = τ := thermal_stationary (stationary h hs ha hab)
  have hh' := thermal_state (κ := κ) hh β
  have hz := amplified_state h hm ha hab hx
  have h' := mixed_pd hr hr' (thermal_pd hh β) hz.1
  dsimp only
  rw [amplify_mixed _ _ _ _ hτ]
  exact ⟨h'.1,mixed_trace _ hh'.2 hz.2,h'.2,mixed_close hr.le hh' hz⟩

theorem production_ae (h : Evolves L P) (ha : 0 ≤ a) (hab : a ≤ b)
    (X τ : Op (ι × κ)) (hp : ∀ t ∈ Icc a b, (amplify (P t a) X).PosDef)
    (ht : ∀ t ∈ Icc a b, trace (amplify (P t a) X) = 1) :
    let ρ := fun t => amplify (P t a) X
    let f := fun t => relEnt (ρ t) τ
    AbsolutelyContinuousOnInterval f a b ∧
      ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt f (-production τ (ρ t) (amplify (L t))) t := by
  intro ρ f
  let l := (ampEval X).restrictScalars ℝ
  have hc : AbsolutelyContinuousOnInterval ρ a b :=
    l.lipschitzWith.comp_absolutelyContinuousOnInterval (h.forwardAC a b ha hab)
  have hf : AbsolutelyContinuousOnInterval f a b :=
    entropy_ac hc (by rwa [uIcc_of_le hab]) (by rwa [uIcc_of_le hab]) τ
  refine ⟨hf,?_⟩
  have hd := hf.ae_differentiableAt
  rw [uIcc_of_le hab,← ae_restrict_iff' measurableSet_Icc,← restrict_Ioo_eq_restrict_Icc] at hd
  filter_upwards [ae_restrict_mem measurableSet_Ioo,hd,h.forward a b ha hab] with t hm ht' hf'
  obtain ⟨A,hA,hdA⟩ := hf'
  have hv := apply_derivative (F := SuperC ι) (G := Op (ι × κ)) l hdA
  change HasDerivAt ρ (amplify A (ρ t)) t at hv
  have he := entropy_deriv hm hp ht hv ht'.hasDerivAt
  rw [mass,amplify_dual hA] at he
  rw [production,neg_neg,mass,← he]
  exact ht'.hasDerivAt

end TwoD.D
