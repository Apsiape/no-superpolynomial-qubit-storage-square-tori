import LaneB.ChannelBand
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


theorem image_cost {F : ℂ → Op ι} (D : Op ι →L[ℂ] Op κ) {B v : ℝ} (hb : 0 ≤ B)
    (h : ∀ t : ℝ, ‖D (F (bottom t))‖ ≤ B * Real.exp (v*|t|)) (t : ℝ) :
    ‖D (kernelPole F t)‖ ≤ (4 * Real.exp (1/4+v^2/2)*B) * (1+t^2)⁻¹ := by
  have hn : 1/2 ≤ ‖bottom t‖ := by
    simpa [bottom] using Complex.abs_im_le_norm (bottom t)
  have he : (-(bottom t)^2).re = 1/4-t^2 := by
    rw [Complex.neg_re,pow_two (bottom t),Complex.mul_re]
    norm_num [bottom]
    ring
  rw [kernelPole,map_smul,norm_smul,norm_div,Complex.norm_exp,he]
  apply (mul_le_mul (div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) hn)
    (h t) (norm_nonneg _) (by positivity)).trans
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have h1 := mul_le_mul_of_nonneg_right (exp_quadratic t v) hb
  rw [Real.exp_add (1/4-t^2)] at h1
  linarith

theorem split_image {F : ℂ → Op ι} (hf : Differentiable ℂ F) (hm : mild F)
    (D : Op ι →L[ℂ] Op κ) {B v : ℝ} (hb : 0 ≤ B)
    (h : ∀ t : ℝ, ‖D (F (bottom t))‖ ≤ B * Real.exp (v*|t|)) :
    ‖D (splitOp F)‖ ≤ 2 * Real.exp (1/4+v^2/2)*B := by
  have hp := Real.pi_pos
  rw [splitOp,map_smul,norm_smul,norm_div,norm_neg,Complex.norm_I,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg hp.le,show ‖(2:ℂ)‖ = 2 by norm_num,one_div,
    inv_mul_le_iff₀ (by positivity),← (D).integral_comp_comm (pole_int hf hm)]
  apply (norm_integral_le_of_norm_le
    (integrable_inv_one_add_sq.const_mul (4*Real.exp (1/4+v^2/2)*B))
      (ae_of_all _ (image_cost D hb h))).trans_eq
  rw [integral_const_mul,integral_univ_inv_one_add_sq]
  ring


def ImageSplitter (w : S → ℝ) (D : Alg d →L[ℂ] Op ι) (R : Alg d →L[ℂ] Alg d) (K H : ℝ) :=
  ∀ E, E.IsHermitian →
    R E + (R E)ᴴ = E ∧ gauge w (R E) ≤ K*gauge w E ∧ ‖D (R E)‖ ≤ H*gauge w E

theorem correct_image {w : S → ℝ} (hw : ∀ x, 0 ≤ w x)
    {D : Alg d →L[ℂ] Op ι} {J : Alg d} {R : Alg d →L[ℂ] Alg d} {K H j : ℝ}
    (hr : ImageSplitter w D R K H) (hk : 1 ≤ K) (hh : 0 ≤ H)
    (hj : J.IsHermitian) (hj' : gauge w J ≤ j) (hs : K^2*j ≤ 1/32) :
    ∃ T : Alg d, (1+T)ᴴ*(1+J)*(1+T) = 1 ∧ gauge w T ≤ 2*K*j ∧
      ‖D T‖ ≤ H*(2*j) := by
  have hn := (gauge_nn hw _).trans hj'
  have hk' := zero_le_one.trans hk
  let b := 2*K*j
  let r := K*(2*j+2*(1+j)*b)
  let f := fun T => R (defect J T)
  have hb : 0 ≤ b := by unfold b; positivity
  obtain ⟨h1,h2⟩ := defect_small hk hn hs
  have hr' : 0 ≤ r := by unfold r; positivity
  have hm (X : Alg d) (hx : gauge w X ≤ b) : gauge w (f X) ≤ b := by
    apply (hr _ (defect_herm hj X)).2.1.trans
    exact (mul_le_mul_of_nonneg_left ((defect_bound hw hj' hx).trans h1) hk').trans_eq
      (by unfold b; ring)
  have hc (X Y : Alg d) (hx : gauge w X ≤ b) (hy : gauge w Y ≤ b) :
      gauge w (f X-f Y) ≤ r*gauge w (X-Y) := by
    unfold f r
    rw [← map_sub,mul_assoc K]
    apply (hr _ ((defect_herm hj X).sub (defect_herm hj Y))).2.1.trans
    exact mul_le_mul_of_nonneg_left (defect_lip hw hj' hx hy) hk'
  obtain ⟨T,hT,ht⟩ := gauge_fix hw hb hr' h2 (R.continuous.comp (defect_cont J)) hm hc
  change R (defect J T) = T at ht
  obtain ⟨h3,_,h4⟩ := hr _ (defect_herm hj T)
  rw [ht] at h3 h4
  exact ⟨T,gram_correct J T h3,hT,h4.trans
    (mul_le_mul_of_nonneg_left ((defect_bound hw hj' hT).trans h1) hh)⟩


end TwoD.B
