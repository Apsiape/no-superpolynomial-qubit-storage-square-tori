import Foundation
import Mathlib.Analysis.ODE.Gronwall
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open Set

def UpperSlope (f : ℝ → ℝ) (x v : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, Tendsto g (𝓝[>] x) (𝓝 v) ∧
    ∀ᶠ y in 𝓝[>] x, (y-x)⁻¹ * (f y - f x) ≤ g y

theorem slope_norm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {x : ℝ} {v : E} (h : HasDerivAt f v x) :
    UpperSlope (fun y => ‖f y‖) x ‖v‖ := by
  refine ⟨_, (h.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x)).norm, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hxy := sub_pos.mpr (show x < y from hy)
  rw [slope, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxy)]
  exact mul_le_mul_of_nonneg_left (norm_sub_norm_le _ _) (by positivity)

theorem slope_sum {τ : Type} (s : Finset τ) (f : τ → ℝ → ℝ) (v : τ → ℝ)
    (x : ℝ) (h : ∀ i ∈ s, UpperSlope (f i) x (v i)) :
    UpperSlope (fun y => ∑ i ∈ s, f i y) x (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨g,hg,bg⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨k,hk,bk⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    refine ⟨_, hg.add hk, ?_⟩
    filter_upwards [bg,bk] with y hy hz
    rw [add_sub_add_comm, mul_add]
    exact add_le_add hy hz

theorem slope_scale {f : ℝ → ℝ} {x v c : ℝ} (h : UpperSlope f x v) (hc : 0 ≤ c) :
    UpperSlope (fun y => c * f y) x (c*v) := by
  obtain ⟨g,hg,bg⟩ := h
  refine ⟨_, hg.const_mul c, ?_⟩
  filter_upwards [bg] with y hy
  rw [← mul_sub, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hy hc

theorem slope_gronwall {f : ℝ → ℝ} {a b K : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (h : ∀ x ∈ Ioo a b, ∃ v, UpperSlope f x v ∧ v ≤ K * f x) :
    f b ≤ f a * Real.exp (K * (b-a)) := by
  rcases hab.eq_or_lt with rfl|hab
  · simp
  have ht : Tendsto (fun x => f x * Real.exp (K * (b-x))) (𝓝[>] a)
      (𝓝 (f a * Real.exp (K * (b-a)))) := by
    have hg := hf.continuousWithinAt (left_mem_Icc.mpr hab.le)
    have hm : 𝓝[>] a ≤ 𝓝[Icc a b] a := nhdsWithin_le_iff.mpr (by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hab)] with x hx hx'
      exact ⟨le_of_lt hx,le_of_lt hx'⟩)
    exact ((show Tendsto f (𝓝[>] a) (𝓝 (f a)) from hg.mono_left hm)).mul
      ((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).rexp.continuousWithinAt)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hab)] with c hc hcb
  have hca : a < c := hc
  have hbc : c < b := hcb
  rw [← gronwallBound_ε0]
  apply le_gronwallBound_of_liminf_deriv_right_le (f' := fun x => K * f x)
    (hf.mono (Icc_subset_Icc hca.le le_rfl)) _ le_rfl (by simp) b (right_mem_Icc.mpr hbc.le)
  intro x hx r hr
  obtain ⟨v,⟨g,hg,bg⟩,hv⟩ := h x ⟨hca.trans_le hx.1,hx.2⟩
  exact ((bg.and (hg.eventually (gt_mem_nhds (hv.trans_lt hr)))).mono fun y hy =>
    hy.1.trans_lt hy.2).frequently

theorem piecewise_gronwall (cuts : Finset ℝ) {f : ℝ → ℝ} {a b K : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (h : ∀ x ∈ Ioo a b, x ∉ cuts → ∃ v, UpperSlope f x v ∧ v ≤ K * f x) :
    f b ≤ f a * Real.exp (K * (b-a)) := by
  induction cuts using Finset.induction_on generalizing a b with
  | empty => exact slope_gronwall hab hf (by simpa using h)
  | @insert c cuts _ ih =>
    by_cases hc : c ∈ Ioo a b
    · have h1 := ih hc.1.le (hf.mono (Icc_subset_Icc le_rfl hc.2.le))
        fun x hx hx' => h x ⟨hx.1,hx.2.trans hc.2⟩ (by simp [hx.2.ne,hx'])
      have h2 := ih hc.2.le (hf.mono (Icc_subset_Icc hc.1.le le_rfl))
        fun x hx hx' => h x ⟨hc.1.trans hx.1,hx.2⟩ (by simp [hx.1.ne',hx'])
      apply h2.trans
      rw [show K*(b-a) = K*(c-a)+K*(b-c) by ring, Real.exp_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    · exact ih hab hf fun x hx hx' => h x hx (by simp [hx',show x ≠ c from ne_of_mem_of_not_mem hx hc])

end TwoD.B
