import LaneD.Diagonal
import LaneD.Bath
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Op ι}
variable {S : Type} [Fintype S] [DecidableEq S] {e : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000

def sample (c : Convention) (β : ℝ) (H Y X : Op ι) : ℂ :=
  ∫ t, A.pairedMode β H (A.jump c β t H Y) X X 0 ∂A.obsMeasure c

theorem sample_average [Nonempty ι] (hh : H.IsHermitian) {μ : Measure (Rotations H)}
    (hμ : HaarLaw H μ) {β a : ℝ} (hb : 0 < β) (ha : 0 < a) (Y X : Op ι) :
    let c := Convention.linewidth a ha
    let p := fun U : Rotations H => sample c β H Y (rotMap U X)
    Integrable p μ ∧ (∫ U, p U ∂μ) = A.negativeTest (G β H) X
      (∑ w ∈ energyGaps H, lineRate a β w • dissipator (component H w Y) X) := by
  intro c p
  let f (w v : ℝ) := cross hh β (component H w Y) (component H v Y)
  let q := fun w v (U : Rotations H) => coefficient c β w v * f w v (rotMap U X)
  have hi (w v : ℝ) : Integrable (q w v) μ :=
    (rot_int hh hμ (f w v) (cross_cont hh β _ _) X).const_mul _
  have he (U : Rotations H) :
      p U = ∑ w ∈ energyGaps H, ∑ v ∈ energyGaps H, q w v U :=
    jump_expanded hh hb c Y (rotMap U X)
  have hj (w : ℝ) : Integrable (fun U => ∑ v ∈ energyGaps H, q w v U) μ :=
    integrable_finsetSum _ fun v _ => hi w v
  rw [funext he]
  refine ⟨integrable_finsetSum _ fun w _ => hj w,?_⟩
  rw [integral_finsetSum _ (fun w _ => hj w),map_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [integral_finsetSum _ (fun v _ => hi w v), Finset.sum_eq_single_of_mem w hw]
  · unfold q f
    rw [integral_const_mul, cross_avg hh hμ,ite_eq_left rfl,cross_diag hh,coef_diag,
      ← Complex.coe_smul,map_smul,smul_eq_mul]
  · intro v _ hv
    unfold q f
    rw [integral_const_mul,cross_avg hh hμ,ite_eq_right (Ne.symm hv),mul_zero]

theorem average_generator {H : Alg e} (hh : H.IsHermitian) {μ : Measure (Rotations H)}
    (hμ : HaarLaw H μ) {β a : ℝ} (hb : 0 < β) (ha : 0 < a) (F : Tests e) (X : Alg e) :
    (∫ U, D (.linewidth a ha) β H (orthList F) (rotMap U X) ∂μ) =
      -(kms (G β H) X (bath (lineRate a β) H F X)).re := by
  let := config_ne e
  let c := Convention.linewidth a ha
  let f := fun x j (U : Rotations H) => sample c β H (letter F x j) (rotMap U X)
  have hi (x : S) (j : Labels e x) : Integrable (f x j) μ :=
    (sample_average hh hμ hb ha (letter F x j) X).1
  have hj (x : S) : Integrable (fun U => ∑ j, f x j U) μ :=
    integrable_finsetSum _ fun j _ => hi x j
  let g := fun U => ∑ x, ∑ j, f x j U
  have hg : Integrable g μ := integrable_finsetSum _ fun x _ => hj x
  have he (U : Rotations H) : D c β H (orthList F) (rotMap U X) = (g U).re :=
    congrArg Complex.re (A.ref_test c β H (orthList F) (rotMap U X) (rotMap U X) hb hh)
  have hv : (∫ U, g U ∂μ) = A.negativeTest (G β H) X (bath (lineRate a β) H F X) := by
    unfold g bath
    rw [integral_finsetSum _ (fun x _ => hj x),map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ (fun j _ => hi x j),map_sum]
    exact Finset.sum_congr rfl fun j _ => (sample_average hh hμ hb ha (letter F x j) X).2
  change (∫ U, D c β H (orthList F) (rotMap U X) ∂μ) = _
  simp_rw [he]
  exact (show (∫ U, (g U).re ∂μ) = (∫ U, g U ∂μ).re from integral_re hg).trans
    (congrArg Complex.re hv)

end TwoD.D
