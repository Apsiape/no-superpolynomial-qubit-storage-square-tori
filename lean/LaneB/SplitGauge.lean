import LaneB.Jump
import LaneB.Dyadic
import LaneB.GaugeIntegral
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


def SplitControl (w : S → ℝ) (F : ℂ → Alg d) (n : ℕ) (B : ℝ) :=
  (∀ t : ℝ, (1+t^2) * gauge w (gaussOp F t) ≤ B) ∧
  (∀ t : ℝ, |t| ≤ 1 → gauge w (gaussOp F t - F 0) ≤ |t| * (2^n * B))

theorem gauss_zero (F : ℂ → Op ι) : gaussOp F 0 = F 0 := by simp [gaussOp]

theorem split_zero_le {w : S → ℝ} {F : ℂ → Alg d} {n : ℕ} {B : ℝ}
    (h : SplitControl w F n B) : gauge w (F 0) ≤ B := by simpa [gauss_zero] using h.1 0

theorem reg_small {w : S → ℝ} (hw : ∀ x, 0 ≤ w x)
    {F : ℂ → Alg d} {n : ℕ} {B : ℝ} (h : SplitControl w F n B)
    {t : ℝ} (ht : t ≠ 0) (ht' : |t| ≤ 1) :
    gauge w (regular F t) ≤ 16*B*coverCost n t := by
  have h0 := split_zero_le h
  have hb := (gauge_nn hw _).trans h0
  have hp := abs_pos.mpr ht
  have hi : 1 ≤ ‖(t:ℂ)+Complex.I‖ := by simpa using Complex.abs_im_le_norm ((t:ℂ)+Complex.I)
  have hj : gauge w (((t:ℂ)+Complex.I)⁻¹ • F 0) ≤ B := by
    rw [gauge_smul,norm_inv]
    exact (mul_le_of_le_one_left (gauge_nn hw _) (inv_le_one_of_one_le₀ hi)).trans h0
  have h1 : gauge w (regular F t) ≤ |t|⁻¹ * gauge w (gaussOp F t-F 0) + B := by
    rw [regular,dslope_of_ne _ (by exact_mod_cast ht : (t:ℂ) ≠ 0),slope,sub_zero,
      vsub_eq_sub,gauss_zero]
    apply (gauge_add hw _ _).trans
    rw [gauge_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs]
    exact add_le_add le_rfl hj
  rw [show 16*B = 4*(4*B) by ring]
  apply cover_small ht' (by positivity)
  · apply h1.trans
    have hpw := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n)
    have h2 := (inv_mul_le_iff₀ hp).mpr (h.2 _ ht')
    linarith [mul_le_mul_of_nonneg_right hpw hb]
  · apply (mul_le_mul_of_nonneg_left h1 hp.le).trans
    rw [mul_add,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
    have h3 : gauge w (gaussOp F t) ≤ B := by
      apply le_trans _ (h.1 t)
      exact le_mul_of_one_le_left (gauge_nn hw _) (by nlinarith [sq_nonneg t])
    linarith [gauge_sub hw (gaussOp F t) (F 0),mul_le_of_le_one_left hb ht']

theorem reg_large {w : S → ℝ} (hw : ∀ x, 0 ≤ w x)
    {F : ℂ → Alg d} {n : ℕ} {B : ℝ} (h : SplitControl w F n B)
    {t : ℝ} (ht : t ≠ 0) (ht' : 1 ≤ |t|) :
    gauge w (regular F t) ≤ 16*B*coverCost n t := by
  have h0 := split_zero_le h
  have hb := (gauge_nn hw _).trans h0
  have hn : (t:ℂ) ≠ 0 := by exact_mod_cast ht
  have hj := ratio_far (z := t) (by norm_num [low]) (by simpa)
  rw [Complex.ofReal_re] at hj
  apply le_trans _ (mul_le_mul_of_nonneg_left (cover_base n t) (by positivity : 0 ≤ 16*B))
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm,regular_eq _ hn]
  apply (mul_le_mul_of_nonneg_left (gauge_sub hw _ _) (by positivity : 0 ≤ 1+t^2)).trans
  rw [mul_add,gauge_smul,gauge_smul,norm_div,Complex.norm_real,Real.norm_eq_abs,
    ← mul_assoc _ ‖(t:ℂ)⁻¹ - _‖]
  apply le_trans (b := B + 2*B) _ (by linarith)
  apply add_le_add _ (mul_le_mul hj h0 (gauge_nn hw _) (by norm_num))
  apply le_trans _ (h.1 t)
  rw [gaussOp,gauge_smul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (div_le_self (norm_nonneg _) ht') (gauge_nn hw _)) (by positivity)

theorem reg_gauge {w : S → ℝ} (hw : ∀ x, 0 ≤ w x)
    {F : ℂ → Alg d} {n : ℕ} {B : ℝ} (h : SplitControl w F n B)
    (hf : Differentiable ℂ F) (hb : mild F) :
    gauge w (∫ t : ℝ, regular F t) ≤ 16*B*((n+1:ℝ)*Real.pi) := by
  apply (gauge_integral_bound hw (regular_real_int hf hb) ((cover_int n).const_mul (16*B)) ?_).trans_eq
  · rw [integral_const_mul,cover_mass]
  filter_upwards [volume.ae_ne (0:ℝ)] with t ht
  rcases le_total |t| 1 with he|he
  · exact reg_small hw h ht he
  · exact reg_large hw h ht he

theorem split_gauge {w : S → ℝ} (hw : ∀ x, 0 ≤ w x)
    {F : ℂ → Alg d} {n : ℕ} {B : ℝ} (h : SplitControl w F n B)
    (hf : Differentiable ℂ F) (hb : mild F) :
    gauge w (splitOp F) ≤ (8*(n+1:ℝ)+1)*B := by
  have hp := Real.pi_pos
  rw [splitOp,pole_move hf hb,gauge_smul,norm_div,norm_neg,Complex.norm_I,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le,show ‖(2:ℂ)‖ = 2 by norm_num,one_div]
  apply (inv_mul_le_iff₀ (by positivity)).mpr
  apply (gauge_add hw _ _).trans
  rw [gauge_smul,norm_mul,Complex.norm_I,mul_one,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg hp.le,show ‖(2:ℂ)‖ = 2 by norm_num]
  exact (add_le_add (reg_gauge hw h hf hb)
    (mul_le_mul_of_nonneg_left (split_zero_le h) (by positivity))).trans_eq (by ring)


end TwoD.B
