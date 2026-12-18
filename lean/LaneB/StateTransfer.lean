import LaneB.StateMetric
import LaneB.Trace
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


theorem state_sq {D : Op ι} (hd : 0 ≤ D) (X : Op ι) :
    stateCost D X ^ 2 = mass (D * (Xᴴ*X)) := by
  have hp : 0 ≤ amp X D := (hd.posSemidef.mul_mul_conjTranspose_same X).nonneg
  have hm : 0 ≤ mass (amp X D) := by simpa [mass] using mass_mono hp
  rw [stateCost,Real.sq_sqrt hm,mass,amp,trace_mul_cycle,trace_mul_comm,mass]

theorem state_nn (D X : Op ι) : 0 ≤ stateCost D X := Real.sqrt_nonneg _

theorem state_swap {A B : Op ι} (ha : 0 ≤ A) (hb : 0 ≤ B) {r : ℝ}
    (hd : hermTraceNorm ((ha.posSemidef.isHermitian).sub hb.posSemidef.isHermitian) ≤ r)
    {X : Op ι} (hx : ‖X‖ ≤ 2) :
    |stateCost A X ^ 2 - stateCost B X ^ 2| ≤ 4*r := by
  have he : ‖(1/4:ℝ) • (Xᴴ*X)‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num),Matrix.l2_opNorm_conjTranspose_mul_self]
    nlinarith [norm_nonneg X]
  have h := (hermTrace_le _ he).trans hd
  rw [Matrix.mul_smul,mass_smul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/4)] at h
  rw [state_sq ha,state_sq hb]
  have hf : mass ((A-B)*(Xᴴ*X)) = mass (A*(Xᴴ*X))-mass (B*(Xᴴ*X)) := by
    rw [sub_mul,mass,trace_sub,Complex.sub_re];rfl
  rw [hf] at h
  linarith

theorem cost_difference {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ r)
    (h : |x^2-y^2| ≤ 4*r) : |x-y| ≤ 2*Real.sqrt r := by
  have h1 := abs_le.mp h
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt hr]
  rcases le_total x y with he|he
  · nlinarith [mul_le_mul_of_nonneg_left he hx]
  · nlinarith [mul_le_mul_of_nonneg_left he hy]

theorem state_transfer {A B : Op ι} (ha : 0 ≤ A) (hb : 0 ≤ B) {r : ℝ} (hr : 0 ≤ r)
    (hd : hermTraceNorm ((ha.posSemidef.isHermitian).sub hb.posSemidef.isHermitian) ≤ r)
    {X : Op ι} (hx : ‖X‖ ≤ 2) :
    |stateCost A X - stateCost B X| ≤ 2*Real.sqrt r :=
  cost_difference (state_nn _ _) (state_nn _ _) hr (state_swap ha hb hd hx)

theorem product_gap {G X Y X' Y' : Op ι} (hx : ‖X‖ ≤ 1) (hx' : ‖X'‖ ≤ 1)
    (hy : ‖Y‖ ≤ 1) :
    rightNorm G (X'*Y'-X*Y) ≤
    rightNorm G (X'-X) + rightNorm G (Y'-Y) + 2*hs (bracket Y G) := by
  have he : (X'*Y'-X*Y)*G = (X'-X)*G*Y + X'*((Y'-Y)*G) + (X'-X)*bracket Y G := by
    unfold bracket
    noncomm_ring
  have h1 : ‖X'-X‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  unfold rightNorm
  rw [he]
  apply (hs_add _ _).trans
  apply add_le_add ((hs_add _ _).trans _) ((hs_left _ _).trans
    (mul_le_mul_of_nonneg_right h1 (hs_nn _)))
  exact add_le_add ((hs_right _ _).trans (mul_le_of_le_one_right (hs_nn _) hy))
    ((hs_left _ _).trans (mul_le_of_le_one_left (hs_nn _) hx'))

theorem norm_contraction_product {X Y : Op ι} (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) :
    ‖X*Y‖ ≤ 1 := (norm_mul_le _ _).trans (mul_le_one₀ hx (norm_nonneg _) hy)


end TwoD.B
