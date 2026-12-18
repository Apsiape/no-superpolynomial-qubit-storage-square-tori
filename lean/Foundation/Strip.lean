import Foundation.Energy
import Mathlib.Analysis.Complex.Hadamard
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open Complex.HadamardThreeLines

theorem s₀_pos (b : Bounds) : 0 < s₀ b := by
  have hm : 0 < b.m₀ := b.hm
  have hi : 0 < b.I₀ := b.hI
  have hj : 0 < b.J₀ := lt_of_lt_of_le one_pos b.hJ
  unfold s₀
  positivity

theorem alpha_pos (b : Bounds) : 0 < alpha b := by
  have := s₀_pos b
  unfold alpha
  positivity

theorem alpha_lt (b : Bounds) : alpha b < 1 := by
  have := s₀_pos b
  unfold alpha
  rw [div_lt_one (by positivity)]
  linarith

theorem xi_pos (b : Bounds) : 0 < xi b := by
  have := s₀_pos b
  have := alpha_pos b
  unfold xi
  positivity

def ce (K : Op ι) (z : ℂ) := NormedSpace.exp (z • K)

theorem ce_zero (K : Op ι) : ce K 0 = 1 := by simp [ce, NormedSpace.exp_zero]

theorem ce_add (K : Op ι) (z w : ℂ) : ce K (z+w) = ce K z * ce K w := by
  unfold ce
  rw [add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl K).smul_left _).smul_right _)

theorem ce_real (K : Op ι) (t : ℝ) : ce K t = boltz (-t) K := by
  rw [ce, Complex.coe_smul, boltz, neg_neg]

theorem ce_unitary {K : Op ι} (hk : K.IsHermitian) (y : ℝ) :
    ce K (y * Complex.I) ∈ unitary (Op ι) := by
  have h : star (ce K (y * Complex.I)) = ce K (-(y * Complex.I)) := by
    change (NormedSpace.exp (_ • K))ᴴ = _
    rw [← Matrix.exp_conjTranspose, conjTranspose_smul, hk.eq]
    simp [ce]
  exact ⟨by rw [h, ← ce_add, neg_add_cancel, ce_zero],
    by rw [h, ← ce_add, add_neg_cancel, ce_zero]⟩

theorem ce_G (K : Op ι) (z : ℂ) : ce K z * G 1 K = G 1 K * ce K z := by
  rw [G, ← neg_neg ((1:ℝ)/2), ← ce_real, smul_mul_assoc, mul_smul_comm,
    ← ce_add, ← ce_add, add_comm]

theorem ce_diff (K : Op ι) : Differentiable ℂ (ce K) := by
  exact fun z => (hasDerivAt_exp_smul_const K z).differentiableAt

def stripFun (K D B : Op ι) (z : ℂ) :=
  vecHS (B * ce K (-z) * D * ce K z * G 1 K)

theorem strip_diff (K D B : Op ι) : Differentiable ℂ (stripFun K D B) :=
  vecHS.differentiable.comp (((((differentiable_const B).mul
    ((ce_diff K).comp differentiable_id.neg)).mul_const D).mul (ce_diff K)).mul_const _)

theorem strip_split (K D B : Op ι) (z : ℂ) :
    ‖stripFun K D B z‖ = hs ((B * ce K ((-z.im : ℝ)*Complex.I)) *
      (kick K (-z.re) D * G 1 K) * ce K (z.im * Complex.I)) := by
  have h : -z = ((-z.im : ℝ) : ℂ)*Complex.I + ((-z.re : ℝ) : ℂ) := by
    rw [Complex.ofReal_neg, Complex.ofReal_neg, neg_mul, ← neg_add, add_comm,
      Complex.re_add_im]
  have hl := ce_add K ((-z.im : ℝ)*Complex.I) ((-z.re : ℝ) : ℂ)
  rw [← h, ce_real] at hl
  have hr := ce_add K (z.re : ℂ) (z.im * Complex.I)
  rw [Complex.re_add_im, ce_real] at hr
  rw [stripFun, vecHS_norm, hl, hr, kick]
  simp only [mul_assoc, ce_G]

theorem strip_left [Nonempty ι] {K : Op ι} (hk : K.IsHermitian) (D B : Op ι) (z : ℂ) :
    ‖stripFun K D B z‖ ≤ ‖B‖ * ‖kick K (-z.re) D‖ := by
  let V : Matrix.unitaryGroup ι ℂ := ⟨_, ce_unitary hk z.im⟩
  let U : Matrix.unitaryGroup ι ℂ := ⟨_, ce_unitary hk (-z.im)⟩
  rw [strip_split, hs_unitary_right V]
  apply (hs_left _ _).trans
  gcongr
  · exact hs_nn _
  · exact (norm_mul_le B (U : Op ι)).trans (by rw [CStarRing.norm_of_mem_unitary U.property, mul_one])
  · exact (hs_left _ _).trans (by rw [hs_G hk, mul_one])

theorem at_half (K D : Op ι) : kick K (-(1/2)) D * G 1 K = G 1 K * D := by
  rw [kick, neg_neg, G, mul_smul_comm, mul_assoc, ← boltz_add, neg_add_cancel]
  simp [boltz, NormedSpace.exp_zero]

theorem strip_right {K : Op ι} (hk : K.IsHermitian) (D B : Op ι) (z : ℂ)
    (hz : z.re = 1/2) (hd : ‖D‖ ≤ 1) : ‖stripFun K D B z‖ ≤ rightNorm (G 1 K) B := by
  let V : Matrix.unitaryGroup ι ℂ := ⟨_, ce_unitary hk z.im⟩
  let U : Matrix.unitaryGroup ι ℂ := ⟨_, ce_unitary hk (-z.im)⟩
  rw [strip_split, hs_unitary_right V, hz, at_half, ← mul_assoc, mul_assoc B, ce_G,
    ← mul_assoc]
  apply (hs_right _ _).trans
  rw [hs_unitary_right U]
  exact mul_le_of_le_one_right (hs_nn _) hd

theorem strip_bdd [Nonempty ι] {K : Op ι} (hk : K.IsHermitian) (D B : Op ι) (s : ℝ) :
    BddAbove ((norm ∘ stripFun K D B) '' verticalClosedStrip (-s) (1/2)) := by
  have hc : Continuous (fun t : ℝ => kick K (-t) D) := by
    have he : Continuous (fun t : ℝ => boltz (-t) K) := by
      simp_rw [← ce_real]
      exact (ce_diff K).continuous.comp Complex.continuous_ofReal
    exact ((he.comp continuous_neg).mul continuous_const).mul he
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s := Set.Icc (-s) (1/2)))
  refine ⟨‖B‖*C, ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact (strip_left hk D B z).trans (mul_le_mul_of_nonneg_left (hC z.re hz) (norm_nonneg _))

theorem strip_bound [Nonempty ι] (b : Bounds) (K D B : Op ι) (hk : K.IsHermitian)
    (hd : ‖D‖ ≤ 1) (hkick : ‖kick K (s₀ b) D‖ ≤ 2) :
    rightNorm (G 1 K) (B*D) ≤ (2*‖B‖)^(1-alpha b) * (rightNorm (G 1 K) B)^(alpha b) := by
  have h := s₀_pos b
  have hl : ∀ z ∈ Complex.re ⁻¹' {-(s₀ b)}, ‖stripFun K D B z‖ ≤ 2 * ‖B‖ := by
    intro z hz
    change z.re = -s₀ b at hz
    apply (strip_left hk D B z).trans
    rw [hz, neg_neg, mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left hkick (norm_nonneg _)
  have ha : ((0:ℂ).re - -s₀ b) / (1/2 - -s₀ b) = alpha b := by
    rw [Complex.zero_re, alpha]
    apply (div_eq_div_iff (by linarith) (by linarith)).mpr
    ring
  have hp := norm_le_interp_of_mem_verticalClosedStrip' (z := 0)
    (show -s₀ b < 1/2 by linarith)
    (show (0:ℂ).re ∈ Set.Icc (-s₀ b) (1/2) by simp; linarith)
    (strip_diff K D B).diffContOnCl (strip_bdd hk D B _) hl
    (fun z hz => strip_right hk D B z hz hd)
  rw [ha] at hp
  simpa only [stripFun, neg_zero, ce_zero, mul_one, vecHS_norm, rightNorm] using hp

end TwoD
