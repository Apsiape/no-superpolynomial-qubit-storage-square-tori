import LaneJ.Barriers
import LaneJ.History

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {S : Type} [Fintype S] [DecidableEq S] {a : Axes S} {d : Sites S}
variable {h r k i s j : ℕ} {e : Track} {w : Removal} {X Y : Alg d}
variable {A B C M N t : ℝ} {D : Drive d}
open Real
set_option maxHeartbeats 1700000

theorem gram_step (X Y : Op ι) (hx : ‖X‖ ≤ t) :
    (Y*X)*(Y*X)ᴴ ≤ t^2 • (Y*Yᴴ) := by
  have hh := gram_bound Xᴴ t (by rwa [Matrix.l2_opNorm_conjTranspose])
  rw [conjTranspose_conjTranspose] at hh
  have ht := amp_mono Y hh
  rw [Matrix.mul_smul,Matrix.smul_mul,mul_one] at ht
  simpa only [conjTranspose_mul,mul_assoc] using ht

theorem ratio_by_both (X Y : Op ι) (hc : IsUnit Y)
    (hx : ‖Y⁻¹*X‖ ≤ exp t) (hi : ‖(Y⁻¹*X)⁻¹‖ ≤ exp t) (hu : IsUnit (Y⁻¹*X)) :
    orderWindow (exp (-(2*t))) (exp (2*t)) (X*Xᴴ) (Y*Yᴴ) := by
  have he : Y*(Y⁻¹*X) = X := by rw [← mul_assoc,inv_right hc,one_mul]
  have hc' : X*(Y⁻¹*X)⁻¹ = Y := by
    calc
      _ = Y * (Y⁻¹*X) * (Y⁻¹*X)⁻¹ := congrArg (fun Z => Z * (Y⁻¹*X)⁻¹) he.symm
      _ = Y := by rw [mul_assoc,inv_right hu,mul_one]
  have h₁ := gram_step _ X hi
  have h₂ := gram_step _ Y hx
  have hsq : exp t^2 = exp (2*t) := by rw [pow_two,← exp_add,two_mul]
  rw [hc',hsq] at h₁
  rw [he,hsq] at h₂
  refine ⟨psd_iff.mpr ?_,psd_iff.mpr h₂⟩
  have he' := mono_m (exp_pos (-(2*t))).le h₁
  rw [smul_smul,← exp_add,neg_add_cancel,exp_zero,one_smul] at he'
  exact he'

theorem ratio_small (X Y : Op ι) (hc : IsUnit Y) (ht : t ≤ 1/2)
    (hx : ‖Y⁻¹*X-1‖ ≤ t) : Close (3*t) (X*Xᴴ) (Y*Yᴴ) := by
  have hp := (norm_nonneg _).trans hx
  have hh := relative_order X Y t hc hx (by linarith)
  have hy := (posSemidef_self_mul_conjTranspose Y).nonneg
  exact ⟨psd_iff.mpr ((scale_m (by nlinarith) hy).trans (psd_iff.mp hh.1)),
    psd_iff.mpr ((psd_iff.mp hh.2).trans (scale_m (by nlinarith) hy))⟩

theorem move_difference (hp : Trail d a k i X r)
    (hy : Expanded d (fourBalls a r) 12 (Y-1) M) :
    ‖X⁻¹*Y*X - 1‖ ≤ M := by
  have ht := expanded_norm (by norm_num) (move_expansion hp hy)
  rw [mul_sub,mul_one,sub_mul,inv_left (trail_unit hp)] at ht
  exact ht

theorem similarity_product (X Y Z : Op ι) (hz : IsUnit Z) :
    (Z⁻¹*X*Z)*(Z⁻¹*Y*Z) = Z⁻¹*(X*Y)*Z := by
  rw [mul_assoc,← mul_assoc Z,← mul_assoc Z,inv_right hz,one_mul]
  simp only [mul_assoc]

theorem inv_of_inv {Z : Op ι} (hz : IsUnit Z) : Z⁻¹⁻¹ = Z :=
  Matrix.inv_eq_left_inv (inv_right hz)

theorem reverse_rel {X Y : Op ι} (hx : IsUnit X) (hy : IsUnit Y) :
    (X⁻¹*Y)⁻¹ = Y⁻¹*X := by
  apply Matrix.inv_eq_left_inv
  rw [mul_assoc,← mul_assoc X,inv_right hx,one_mul,inv_left hy]

end TwoD.J
