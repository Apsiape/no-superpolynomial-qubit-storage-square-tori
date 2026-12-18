import LaneJ.Chain

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

theorem hs_sub (A B : Op ι) : hs (A-B) ≤ hs A + hs B := by
  simp only [← vecHS_norm,map_sub]
  exact norm_sub_le _ _

theorem product_error (W X Y A B : Op ι) (hy : HC Y) (ha : HC A) :
    rightNorm W (A*B-X*Y) ≤ rightNorm W (B-Y)+rightNorm W (A-X)+‖A-X‖*defect W Y := by
  have he : (A*B-X*Y)*W =
      A*((B-Y)*W) + (A-X)*W*Y + (A-X)*bracket Y W := by
    unfold bracket
    noncomm_ring
  rw [rightNorm,he]
  refine (hs_add _ _).trans (add_le_add ((hs_add _ _).trans ?_) (hs_left _ _))
  refine add_le_add ((hs_left _ _).trans (mul_le_of_le_one_left (hs_nn _) ha.2))
      ((hs_right _ _).trans (mul_le_of_le_one_right (hs_nn _) hy.2))

theorem diff_bound {X Y : Op ι} (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) : ‖X-Y‖ ≤ 2 :=
  (norm_sub_le _ _).trans (by linarith)

theorem mul_bound {X Y : Op ι} (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) : ‖X*Y‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hx).trans hy)

def fourNear (W X Y A B : Op ι) (b : ℝ) :=
  rightNorm W (A-X) ≤ b ∧ rightNorm W (B-Y) ≤ b ∧
  rightNorm W (A*B-X*Y) ≤ b ∧ rightNorm W (B*A-Y*X) ≤ b

theorem four_near {W X Y A B : Op ι} {b : ℝ} (hx : HC X) (hy : HC Y)
    (ha : HC A) (hb : HC B) (hax : rightNorm W (A-X) ≤ b) (hby : rightNorm W (B-Y) ≤ b) :
    fourNear W X Y A B (2*b+2*(defect W X + defect W Y)) := by
  have hx' : 0 ≤ defect W X := hs_nn _
  have hy' : 0 ≤ defect W Y := hs_nn _
  have h : 0 ≤ b := (hs_nn _).trans hax
  refine ⟨by linarith,by linarith,?_,?_⟩
  · linarith [product_error W X Y A B hy ha,
      mul_le_mul_of_nonneg_right (diff_bound ha.2 hx.2) hy']
  · linarith [product_error W Y X B A hx hb,
      mul_le_mul_of_nonneg_right (diff_bound hb.2 hy.2) hx']

def traceTest (ρ σ : Op ι) (ε : ℝ) :=
  ∀ A : Op ι, ‖A‖ ≤ 2 → |evalSq ρ A - evalSq σ A| ≤ 4*ε

theorem trace_transfer {W ρ A : Op ι} {ε : ℝ} (he : 0 ≤ ε) (hρ : ρ.PosSemidef) (h : traceTest ρ (W*Wᴴ) ε)
    (ha : ‖A‖ ≤ 2) :
    evalSq ρ A ≤ (rightNorm W A + 2*√ε)^2 ∧
    rightNorm W A ≤ √(evalSq ρ A) + 2*√ε := by
  have ht := abs_le.mp (h A ha)
  rw [eval_amp] at ht
  have hr : 0 ≤ rightNorm W A := hs_nn _
  constructor
  · nlinarith [Real.sq_sqrt he,mul_nonneg hr (Real.sqrt_nonneg ε)]
  · apply le_of_sq_le_sq _ (by positivity)
    nlinarith [Real.sq_sqrt he,Real.sq_sqrt (eval_pos hρ A),
      mul_nonneg (Real.sqrt_nonneg (evalSq ρ A)) (Real.sqrt_nonneg ε)]

variable {R : Type} [Fintype R]

theorem union_cost {B : Type} [Fintype B] (f : R → B → ℝ) (w : R → ℝ)
    (bad : R → Prop) [DecidablePred bad] {δ : ℝ}
    (h : ∀ i, (if bad i then w i else 0) ≤ ∑ j, f i j)
    (hj : ∀ j, ∑ i, f i j ≤ δ) :
    ∑ i, (if bad i then w i else 0) ≤ Fintype.card B * δ := by
  apply (Finset.sum_le_sum fun i _ => h i).trans
  rw [Finset.sum_comm]
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun j _ => hj j)

theorem mixture_error {w : R → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (bad : R → Prop) [DecidablePred bad] {b δ : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ δ)
    (hbad : ∑ i, (if bad i then w i else 0) ≤ δ)
    {ρ : Op ι} {E : R → Op ι} (hg : ∀ i, ¬ bad i → evalSq ρ (E i) ≤ b^2)
    (hm : ∀ i, evalSq ρ (E i) ≤ 4) :
    rms (fun i => w i • ρ) E ≤ b+2*√δ := by
  have hi (i) : evalSq (w i • ρ) (E i) ≤ w i * b^2 + 4*(if bad i then w i else 0) := by
    rw [evalSq,smul_mul_assoc,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
    change w i * evalSq ρ (E i) ≤ _
    split_ifs with h
    · nlinarith [mul_le_mul_of_nonneg_left (hm i) (hw i),mul_nonneg (hw i) (sq_nonneg b)]
    · simpa using mul_le_mul_of_nonneg_left (hg i h) (hw i)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,(Finset.sum_le_sum (fun i _ => hi i)).trans ?_⟩
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum, hs]
  nlinarith [Real.sq_sqrt hd,mul_nonneg hb (Real.sqrt_nonneg δ)]

theorem unit_cost {ρ : Op ι} (hp : ρ.PosSemidef) (hm : mass ρ = 1)
    {A : Op ι} (ha : ‖A‖ ≤ 2) : evalSq ρ A ≤ 4 := by
  obtain ⟨W,rfl⟩ := factor_state hp
  have hn : hs W = 1 := by
    rw [mass,trace_mul_comm] at hm
    rw [hs,hsSq,hm,Real.sqrt_one]
  rw [eval_amp]
  apply (pow_le_pow_left₀ (hs_nn _) ((hs_left A W).trans
    (by rw [hn,mul_one]; exact ha : ‖A‖ * hs W ≤ 2)) 2).trans
  norm_num

end TwoD.J
