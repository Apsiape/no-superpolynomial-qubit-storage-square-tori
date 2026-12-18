import LaneD.BareShape
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

theorem obs_sfinite (c : Convention) : SFinite (obsMeasure c) := by
  cases c <;> unfold obsMeasure <;> infer_instance

theorem nonnegative_prod {α γ : Type} [MeasurableSpace α] [MeasurableSpace γ]
    {μ : Measure α} {ν : Measure γ} [SFinite ν] {f : α × γ → ℝ}
    (hm : StronglyMeasurable f) (hn : ∀ x, 0 ≤ f x)
    (hi : ∀ x, Integrable (fun y => f (x,y)) ν) {G : α → ℝ} (hg : Integrable G μ)
    (hb : ∀ x, (∫ y, f (x,y) ∂ν) ≤ G x) : Integrable f (μ.prod ν) := by
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall hi,?_⟩
  simp only [Real.norm_of_nonneg (hn _)]
  apply hg.mono' hm.integral_prod_right'.aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_of_nonneg (integral_nonneg fun y => hn (x,y))]
  exact hb x

theorem pay_integral (c : Convention) (f : ℝ → ℝ × ℝ → ℝ)
    (hc : Continuous (Function.uncurry f)) (hn : ∀ y p, 0 ≤ f y p)
    (hi : ∀ y l, Integrable (fun r => f y (l,r)))
    (hj : ∀ y, Integrable (fun l => ∫ r, f y (l,r)) (obsMeasure c))
    {G : ℝ → ℝ} (hg : Integrable G) (hb : ∀ y, (∫ l, ∫ r, f y (l,r) ∂volume ∂obsMeasure c) ≤ G y)
    {B Q : ℝ} (hB : 0 ≤ B) (hQ : 0 ≤ Q)
    (hl : ∀ l ∈ window, Integrable (fun r => ∫ y, f y (l,r)) →
      B ≤ Q * (∫ r, ∫ y, f y (l,r))) :
    B ≤ Q * ∫ y, G y := by
  let := obs_sfinite c
  let μ := (obsMeasure c).prod (volume : Measure ℝ)
  have h1 (y : ℝ) : Integrable (f y) μ :=
    nonnegative_prod (hc.comp (continuous_const.prodMk continuous_id)).stronglyMeasurable
      (hn y) (hi y) (hj y) (fun _ => le_rfl)
  have h2 (y : ℝ) : (∫ p, f y p ∂μ) ≤ G y := by
    rw [integral_prod (f y) (h1 y)]
    exact hb y
  have h3 : Integrable (Function.uncurry f) (volume.prod μ) :=
    nonnegative_prod hc.stronglyMeasurable (fun p => hn p.1 p.2) h1 hg h2
  have h4 : Integrable (fun p => ∫ y, f y p) μ := h3.integral_prod_right
  have h5 := integral_mono h3.integral_prod_left hg h2
  change (∫ y, ∫ p, f y p ∂μ) ≤ _ at h5
  rw [integral_integral_swap h3,integral_prod _ h4] at h5
  apply le_trans _ (mul_le_mul_of_nonneg_left h5 hQ)
  have h6 := h4.integral_prod_left
  apply (le_mul_of_one_le_left hB (obs_mass c).2).trans
  rw [← smul_eq_mul,← Measure.real,← setIntegral_const,← integral_const_mul]
  apply le_trans _ (setIntegral_le_integral (h6.const_mul Q) (s := window)
    (Eventually.of_forall fun l => mul_nonneg hQ (integral_nonneg fun r =>
      integral_nonneg fun y => hn y (l,r))))
  apply integral_mono_ae (integrableOn_const (obs_mass c).1) (h6.const_mul Q).integrableOn
  filter_upwards [ae_restrict_mem (show MeasurableSet window from measurableSet_Icc),
    ae_restrict_of_ae h4.prod_right_ae] with l hmem hint
  exact hl l hmem hint

end TwoD.D
