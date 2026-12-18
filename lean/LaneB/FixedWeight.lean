import LaneB.Register
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


def orderBox (A : Op ι) (b : ℝ) (Y : Op ι) :=
  A ≤ b • Y ∧ Y ≤ b • A

def possible (F : Set (Op ι)) (A : Op ι) (b : ℝ) :=
  {Y : Op ι | ‖Y‖ ≤ ‖A‖ ∧ ∀ U ∈ F, orderBox A b (amp U Y)}

theorem possible_compact (F : Set (Op ι)) (A : Op ι) (b : ℝ) :
    IsCompact (possible F A b) := by
  have h : IsClosed {Y : Op ι | ∀ U ∈ F, orderBox A b (amp U Y)} := by
    simp only [Set.setOf_forall]
    apply isClosed_iInter
    intro U
    apply isClosed_iInter
    intro _
    have hc : Continuous (fun Y => amp U Y) := (continuous_const.mul continuous_id).mul_const _
    exact (isClosed_le continuous_const (hc.const_smul b)).inter
      (isClosed_le hc continuous_const)
  simpa only [possible,Metric.closedBall,dist_zero_right,Set.setOf_and] using
    (isCompact_closedBall (0 : Op ι) ‖A‖).inter_right h

theorem box_midpoint {A X Y : Op ι} {b : ℝ} (h : orderBox A b X) (k : orderBox A b Y) :
    orderBox A b ((2:ℝ)⁻¹ • (X+Y)) := by
  have e (Z : Op ι) : (2:ℝ)⁻¹ • (Z+Z) = Z := by
    rw [← two_smul ℝ,smul_smul,inv_mul_cancel₀ (by norm_num),one_smul]
  have f := smul_le_smul_of_nonneg_left (add_le_add h.1 k.1) (show (0:ℝ) ≤ 2⁻¹ by norm_num)
  have g := smul_le_smul_of_nonneg_left (add_le_add h.2 k.2) (show (0:ℝ) ≤ 2⁻¹ by norm_num)
  rw [e,← smul_add,smul_comm] at f
  rw [e (b • A)] at g
  exact ⟨f,g⟩

theorem possible_midpoint {F : Set (Op ι)} {A X Y : Op ι} {b : ℝ}
    (hx : X ∈ possible F A b) (hy : Y ∈ possible F A b) :
    (2:ℝ)⁻¹ • (X+Y) ∈ possible F A b := by
  refine ⟨?_,fun U hu => ?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    linarith [norm_add_le X Y,hx.1,hy.1]
  · simpa only [amp,Matrix.mul_smul,Matrix.smul_mul,mul_add,add_mul] using
      box_midpoint (hx.2 U hu) (hy.2 U hu)

theorem middle_unique {X Y : Op ι} (he : hs Y = hs X)
    (hm : hs X ≤ hs ((2:ℝ)⁻¹ • (X+Y))) : X = Y := by
  have g := parallelogram_law_with_norm ℂ (vecHS X) (vecHS Y)
  rw [← map_add,← map_sub,vecHS_norm,vecHS_norm,vecHS_norm,vecHS_norm,he] at g
  have h := pow_le_pow_left₀ (hs_nn _) hm 2
  rw [hs_real_smul,abs_of_pos (by positivity)] at h
  have h0 : ‖vecHS (X-Y)‖ = 0 := by
    rw [vecHS_norm]
    nlinarith [hs_nn (X-Y)]
  have hz := norm_eq_zero.mp h0
  ext i j
  have e := congrArg (fun z => z (i,j)) hz
  exact sub_eq_zero.mp e

theorem fixed_weight {F : Set (Op ι)} (hid : 1 ∈ F) (hu : ∀ U ∈ F, U ∈ unitary (Op ι))
    (hm : ∀ U ∈ F, ∀ V ∈ F, U*V ∈ F) {A : Op ι} {b : ℝ}
    (h : ∀ U ∈ F, orderBox A b (amp U A)) :
    ∃ Y, orderBox A b Y ∧ ∀ U ∈ F, Commute U Y := by
  have ha : A ∈ possible F A b := ⟨le_rfl,h⟩
  obtain ⟨Y,hy,hmin⟩ := (possible_compact F A b).exists_isMinOn ⟨A,ha⟩
    (show ContinuousOn (fun X : Op ι => ‖vecHS X‖) _ from vecHS.continuous.norm.continuousOn)
  have hleast (Z : Op ι) (hz : Z ∈ possible F A b) : hs Y ≤ hs Z := by
    rw [← vecHS_norm,← vecHS_norm]
    exact hmin hz
  refine ⟨Y,by simpa only [amp,one_mul,conjTranspose_one,mul_one] using hy.2 1 hid,?_⟩
  intro U hU
  have h1 := hu U hU
  have hg : amp U Y ∈ possible F A b := by
    refine ⟨?_,fun V hV => ?_⟩
    · have h2 := unitary_bound h1
      have h3 := unitary_bound (unitary_star h1)
      apply (norm_mul_le _ _).trans
      apply (mul_le_of_le_one_right (norm_nonneg _) h3).trans
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) h2).trans hy.1)
    · rw [← amp_mul]
      exact hy.2 (V*U) (hm V hV U hU)
  have he : hs (amp U Y) = hs Y := by
    rw [amp,hs_unitary_right (⟨_,unitary_star h1⟩ : Matrix.unitaryGroup ι ℂ),
      hs_unitary_left (⟨_,h1⟩ : Matrix.unitaryGroup ι ℂ)]
  have e := middle_unique he (hleast _ (possible_midpoint hy hg))
  have g := congrArg (fun T => T*U) e
  change Y*U = U*Y*Uᴴ*U at g
  rw [mul_assoc,show Uᴴ*U = 1 from h1.1,mul_one] at g
  exact g.symm


end TwoD.B
