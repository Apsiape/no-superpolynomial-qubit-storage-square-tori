import LaneD.Orthogonality
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Op ι}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

theorem tan_zero (hh : H.IsHermitian) (β w : ℝ) (Y : Op ι) :
    A.tanMap β H ((component H w Y)ᴴ * component H w Y) = 0 := by
  apply A.rotate_injective hh.eigenvectorUnitary
  ext i j
  rw [A.tanMap,A.rotate_calc hh,map_zero,Matrix.zero_apply]
  by_cases he : hh.eigenvalues i = hh.eigenvalues j
  · simp [he,Real.tanh_eq]
  rw [map_mul,A.rot_star,Matrix.mul_apply]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro k _
  rw [conjTranspose_apply,component_entry hh,component_entry hh]
  split_ifs with hi hj
  · exact (he (by linarith)).elim
  all_goals simp

theorem cross_diag (hh : H.IsHermitian) (β w : ℝ) (Y X : Op ι) :
    cross hh β (component H w Y) (component H w Y) X =
      A.negativeTest (G β H) X (dissipator (component H w Y) X) := by
  have he : A.coherent hh β X ((component H w Y)ᴴ * component H w Y) = 0 := by
    change Complex.I • bracket ((Complex.I/2) • A.tanMap β H _) X = 0
    rw [tan_zero hh]
    simp [bracket]
  rw [cross,crossOp,he,zero_add]
  rfl

theorem line_abs (β a t w : ℝ) (ha : 0 < a) :
    star (multiplier β t w (.linewidth a ha)) * multiplier β t w (.linewidth a ha) =
      (lineRate a β w : ℂ) := by
  rw [multiplier,Complex.star_def,← Complex.exp_conj,← Complex.exp_add,lineRate,Complex.ofReal_exp]
  congr 1
  simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring

theorem rot_int [Nonempty ι] (hh : H.IsHermitian) {μ : Measure (Rotations H)}
    (hμ : HaarLaw H μ) (f : Op ι → ℂ) (hf : Continuous f) (X : Op ι) :
    Integrable (fun U => f (rotMap U X)) μ := by
  have := hμ.1
  have := rotations_compact hh
  have hc := hf.comp ((rot_cont H).clm_apply (continuous_const (y := X)))
  exact hc.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

def coefficient (c : Convention) (β w v : ℝ) : ℂ :=
  ∫ t, star (multiplier β t w c) * multiplier β t v c ∂A.obsMeasure c

theorem coef_integrable {β : ℝ} (hb : 0 < β) (c : Convention) (w v : ℝ) :
    Integrable (fun t => star (multiplier β t w c) * multiplier β t v c) (A.obsMeasure c) := by
  have h (z : ℝ) : MemLp (fun t => multiplier β t z c) 2 (A.obsMeasure c) :=
    (memLp_two_iff_integrable_sq_norm (A.multiplier_cont β z c).aestronglyMeasurable).mpr
      (A.multiplier_L2 hb z c)
  exact (h w).star.integrable_mul (h v)

theorem coef_diag (β a w : ℝ) (ha : 0 < a) :
    coefficient (.linewidth a ha) β w w = (lineRate a β w : ℂ) := by
  simp only [coefficient,line_abs,A.obsMeasure,integral_smul_measure]
  simp [integral_const,Measure.real,Real.volume_Icc,← Complex.coe_smul]
  norm_num
  ring

theorem jump_expanded (hh : H.IsHermitian) {β : ℝ} (hb : 0 < β) (c : Convention) (Y X : Op ι) :
    (∫ t, A.pairedMode β H (A.jump c β t H Y) X X 0 ∂A.obsMeasure c) =
      ∑ w ∈ energyGaps H, ∑ v ∈ energyGaps H,
        coefficient c β w v * cross hh β (component H w Y) (component H v Y) X := by
  simp only [A.jump,cross_expansion hh]
  rw [integral_finsetSum _ (fun w _ => integrable_finsetSum _ (fun v _ =>
    (coef_integrable hb c w v).mul_const _))]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [integral_finsetSum _ (fun v _ => (coef_integrable hb c w v).mul_const _)]
  exact Finset.sum_congr rfl fun v _ => integral_mul_const _ _

end TwoD.D
