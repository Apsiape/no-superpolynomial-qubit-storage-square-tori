import LaneB.Partition
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open Complex.HadamardThreeLines

def mix (K D X : Op ι) (z : ℂ) :=
  vecHS (X * ce K (-z) * ce D z * G 1 D)

theorem mix_diff (K D X : Op ι) : Differentiable ℂ (mix K D X) :=
  vecHS.differentiable.comp ((((differentiable_const X).mul
    ((ce_diff K).comp differentiable_id.neg)).mul (ce_diff D)).mul_const _)

theorem mix_split (K D X : Op ι) (z : ℂ) :
    ‖mix K D X z‖ = hs ((X * ce K ((-z.im : ℝ)*Complex.I)) *
      (ratioFlow K D (-z.re) * G 1 D) * ce D (z.im * Complex.I)) := by
  have h : -z = ((-z.im : ℝ) : ℂ)*Complex.I + ((-z.re : ℝ) : ℂ) := by
    rw [Complex.ofReal_neg, Complex.ofReal_neg, neg_mul, ← neg_add, add_comm, Complex.re_add_im]
  have hl := ce_add K ((-z.im : ℝ)*Complex.I) ((-z.re : ℝ) : ℂ)
  rw [← h, ce_real] at hl
  have hr := ce_add D (z.re : ℂ) (z.im * Complex.I)
  rw [Complex.re_add_im, ce_real] at hr
  rw [mix, vecHS_norm, hl, hr, ratioFlow]
  simp only [mul_assoc, ce_G]

theorem mix_left [Nonempty ι] {K D : Op ι} (hk : K.IsHermitian) (hd : D.IsHermitian)
    (X : Op ι) (z : ℂ) : ‖mix K D X z‖ ≤ ‖X‖ * ‖ratioFlow K D (-z.re)‖ := by
  let V : Matrix.unitaryGroup ι ℂ := ⟨_, ce_unitary hd z.im⟩
  let U : Matrix.unitaryGroup ι ℂ := ⟨_, ce_unitary hk (-z.im)⟩
  rw [mix_split, hs_unitary_right V]
  apply (hs_left _ _).trans
  gcongr
  · exact hs_nn _
  · exact (norm_mul_le X (U : Op ι)).trans (by rw [CStarRing.norm_of_mem_unitary U.property, mul_one])
  · exact (hs_left _ _).trans (by rw [hs_G hd, mul_one])

theorem mix_bdd [Nonempty ι] {K D : Op ι} (hk : K.IsHermitian) (hd : D.IsHermitian)
    (X : Op ι) (s : ℝ) :
    BddAbove ((norm ∘ mix K D X) '' verticalClosedStrip (-s) (1/2)) := by
  have hc : Continuous (fun t : ℝ => ratioFlow K D (-t)) :=
    (continuous_iff_continuousAt.mpr fun u => (ratioFlow_deriv K D u).continuousAt).comp continuous_neg
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s := Set.Icc (-s) (1/2)))
  refine ⟨‖X‖*C, ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact (mix_left hk hd X z).trans (mul_le_mul_of_nonneg_left (hC z.re hz) (norm_nonneg _))

def zRatio (K D : Op ι) := Real.sqrt (partition 1 K) / Real.sqrt (partition 1 D)

theorem mix_half [Nonempty ι] {K : Op ι} (hk : K.IsHermitian) (D : Op ι) :
    ratioFlow K D (-(1/2)) * G 1 D = zRatio K D • G 1 K := by
  rw [ratioFlow, neg_neg, G, G, mul_smul_comm, mul_assoc, ← boltz_add, neg_add_cancel]
  have he : boltz 0 D = 1 := by simp [boltz,NormedSpace.exp_zero]
  rw [he,mul_one,smul_smul,zRatio,div_eq_mul_inv (Real.sqrt _),mul_right_comm,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (partition_pos hk _)).ne', one_mul]

theorem mix_right [Nonempty ι] {K D : Op ι} (hk : K.IsHermitian) (hd : D.IsHermitian)
    (X : Op ι) (z : ℂ) (hz : z.re = 1/2) :
    ‖mix K D X z‖ = zRatio K D * rightNorm (G 1 K) X := by
  let V : Matrix.unitaryGroup ι ℂ := ⟨_, ce_unitary hd z.im⟩
  let U : Matrix.unitaryGroup ι ℂ := ⟨_, ce_unitary hk (-z.im)⟩
  have hn : 0 ≤ zRatio K D := by unfold zRatio; positivity
  rw [mix_split, hs_unitary_right V, hz, mix_half hk, mul_smul_comm, hs_real_smul,
    abs_of_nonneg hn, mul_assoc, ce_G, ← mul_assoc, hs_unitary_right U]
  rfl

theorem weight_strip [Nonempty ι] (b : Bounds) {K D : Op ι} (hk : K.IsHermitian)
    (hd : D.IsHermitian) (X : Op ι) {M : ℝ} (hm : 0 < M)
    (hl : ‖ratioFlow K D (s₀ b)‖ ≤ M) (hr : zRatio K D ≤ M) :
    rightNorm (G 1 D) X ≤ M * ‖X‖^(1-alpha b) * (rightNorm (G 1 K) X)^(alpha b) := by
  have h := s₀_pos b
  have ha : ((0:ℂ).re - -s₀ b) / (1/2 - -s₀ b) = alpha b := by
    rw [Complex.zero_re,alpha]
    apply (div_eq_div_iff (by linarith) (by linarith)).mpr
    ring
  have e1 : ∀ z ∈ Complex.re ⁻¹' {-(s₀ b)}, ‖mix K D X z‖ ≤ M * ‖X‖ := by
    intro z hz
    change z.re = -s₀ b at hz
    apply (mix_left hk hd X z).trans
    rw [hz,neg_neg,mul_comm M]
    exact mul_le_mul_of_nonneg_left hl (norm_nonneg _)
  have e2 : ∀ z ∈ Complex.re ⁻¹' {(1:ℝ)/2},
      ‖mix K D X z‖ ≤ M * rightNorm (G 1 K) X := by
    intro z hz
    rw [mix_right hk hd X z hz]
    exact mul_le_mul_of_nonneg_right hr (hs_nn _)
  have hp := norm_le_interp_of_mem_verticalClosedStrip' (z := 0)
    (show -s₀ b < 1/2 by linarith)
    (show (0:ℂ).re ∈ Set.Icc (-s₀ b) (1/2) by simp; linarith)
    (mix_diff K D X).diffContOnCl (mix_bdd hk hd X _) e1 e2
  rw [ha, Real.mul_rpow hm.le (norm_nonneg _),Real.mul_rpow hm.le (show 0 ≤ rightNorm _ _ from hs_nn _),
    mul_mul_mul_comm, ← Real.rpow_add hm, sub_add_cancel, Real.rpow_one, ← mul_assoc] at hp
  simpa only [mix,neg_zero,ce_zero,mul_one,vecHS_norm,rightNorm] using hp

end TwoD.B
