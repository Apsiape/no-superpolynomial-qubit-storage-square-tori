import LaneB.Polar
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def stripHalf (f : ℂ → E) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, |z.im| ≤ 1/2 → ‖f z‖ ≤ C

def smearAt (y : ℝ) (f : ℝ → E) := ∫ t : ℝ, lineK y t • f t

theorem lineK_integrable {y : ℝ} (hy : |y| ≤ 1/2) : Integrable (lineK y) :=
  cutKernel_int hy

theorem smear_int {y : ℝ} (hy : |y| ≤ 1/2) {f : ℝ → E} (hc : Continuous f)
    {C : ℝ} (h : ∀ x, ‖f x‖ ≤ C) : Integrable (fun t : ℝ => lineK y t • f t) := by
  refine ((lineK_integrable hy).norm.mul_const C).mono'
    ((lineK_cont _).smul hc).aestronglyMeasurable ?_
  filter_upwards with t
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (h t) (norm_nonneg _)

theorem kernel_shift {f : ℂ → E} (hf : Differentiable ℂ f) (hb : stripHalf f)
    {b : ℝ} (hy : |b| ≤ 1/2) :
    smearAt b (fun t => f (t+b*Complex.I)) = smearAt 0 (fun t => f t) := by
  obtain ⟨C,hc,h⟩ := hb
  let F := fun z => cutKernel z • f z
  have hd : Differentiable ℂ F := cutKernel_differentiable.smul hf
  have hu (a : ℝ) (ha : |a| ≤ 1/2) : Integrable (fun t : ℝ => F (t+a*Complex.I)) := by
    apply smear_int ha (f := fun t => f (t+a*Complex.I)) (hf.continuous.comp (by fun_prop)) (C := C)
    intro t
    apply h
    simpa using ha
  have hl : Integrable (fun t : ℝ => F t) := by simpa using hu 0 (by norm_num)
  have ht := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have he := horizontal_shift F b hd hl (hu b hy)
    (fun T => (Real.exp (|(0:ℝ)|+2)/normalizer) * Real.exp (-T) * C)
    (by simpa using (ht.const_mul (Real.exp (|(0:ℝ)|+2)/normalizer)).mul_const C) (by
      intro T y hY
      have hy' : |y| ≤ 1/2 := (show |y| ≤ |b| by
        simpa using Set.abs_sub_left_of_mem_uIcc hY).trans hy
      unfold F
      rw [norm_smul]
      apply mul_le_mul _ (h _ (by simpa using hy')) (norm_nonneg _)
      · have hn := normalizer_pos
        positivity
      · simpa [modulate] using modulate_bound 0 T hy')
  simpa only [smearAt,lineK_zero] using! he

theorem ce_i_bound {K : Op ι} (hk : K.IsHermitian) :
    stripHalf (fun z => ce K (z*Complex.I)) := by
  obtain ⟨C,hc,hh⟩ := ce_bound hk
  refine ⟨C,hc,fun z hz => hh _ ?_⟩
  simpa using hz.trans (show (1:ℝ)/2 ≤ 1 by norm_num)

end TwoD.B
