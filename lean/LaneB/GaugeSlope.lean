import LaneB.Gauge
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


theorem gauge_slope {w : S → ℝ} (hw : ∀ x, 0 ≤ w x) {f : ℝ → Alg d}
    {x : ℝ} {v : Alg d} (h : HasDerivAt f v x) :
    UpperSlope (fun t => gauge w (f t)) x (gauge w v) := by
  refine ⟨_,(gauge_cont w).continuousAt.tendsto.comp
    (h.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x)),?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hx := sub_pos.mpr (show x < t from ht)
  rw [Function.comp_apply,slope,vsub_eq_sub,← Complex.coe_smul,gauge_smul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx)]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hx).le
  exact sub_le_iff_le_add.mpr (by simpa only [sub_add_cancel] using gauge_add hw (f t-f x) (f x))

theorem gauge_lipschitz {w : S → ℝ} (hw : ∀ x, 0 ≤ w x) {f : ℝ → Alg d}
    {a b B : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (hd : ∀ x ∈ Set.Ico a b, ∃ V, HasDerivAt f V x ∧ gauge w V ≤ B) :
    gauge w (f b-f a) ≤ B*(b-a) := by
  let F := fun t => gauge w (f t-f a)
  have hc : Continuous F := (gauge_cont w).comp (hf.sub continuous_const)
  have h0 : F a ≤ 0 := by simp [F,gauge_zero]
  have he : F b ≤ gronwallBound 0 0 B (b-a) := by
    apply le_gronwallBound_of_liminf_deriv_right_le (f' := fun _ => B)
      hc.continuousOn _ h0 (by simp) b (Set.right_mem_Icc.mpr hab)
    intro x hx r hr
    obtain ⟨V,hv,hB⟩ := hd x hx
    obtain ⟨g,hg,hg'⟩ := gauge_slope hw (hv.sub_const (f a))
    exact ((hg'.and (hg.eventually (gt_mem_nhds (hB.trans_lt hr)))).mono fun y hy =>
      hy.1.trans_lt hy.2).frequently
  simpa only [F,gronwallBound_K0,zero_add] using he

theorem gauge_at_zero {w : S → ℝ} (hw : ∀ x, 0 ≤ w x) {f : ℝ → Alg d}
    {B : ℝ} (hf : Continuous f) (hd : ∀ x, |x| ≤ 1 → ∃ V, HasDerivAt f V x ∧ gauge w V ≤ B)
    {t : ℝ} (ht : |t| ≤ 1) :
    gauge w (f t - f 0) ≤ B * |t| := by
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h,← sub_zero t] 
    simpa only [sub_zero] using gauge_lipschitz hw h hf (B := B)
      (fun x hx => hd x (by rw [abs_of_nonneg hx.1]; exact hx.2.le.trans ((le_abs_self t).trans ht)))
  · rw [← gauge_neg,neg_sub,abs_of_nonpos h,← zero_sub t]
    simpa only [zero_sub] using gauge_lipschitz hw h hf (B := B)
      (fun x hx => hd x (by rw [abs_of_nonpos hx.2.le]; exact (neg_le_neg hx.1).trans ((neg_le_abs t).trans ht)))


end TwoD.B
