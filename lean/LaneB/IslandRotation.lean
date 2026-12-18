import LaneB.Avoidance
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {τ : Type} [Fintype τ]

theorem right_rotate (U : Matrix.unitaryGroup ι ℂ) (W X : Op ι) :
    rightNorm (rotate U W) (rotate U X) = rightNorm W X := by
  rw [rightNorm,← map_mul,rotate_hs]
  rfl

theorem unrotate_left (U : Matrix.unitaryGroup ι ℂ) (X : Op ι) :
    rotate U (rotate (star U) X) = X := by
  rw [rotate,rotate,Unitary.conjStarAlgAut_star_apply,Unitary.conjStarAlgAut_star_apply,show star ((star U : unitary (Op ι)) : Op ι) = (U : Op ι) from star_star _]
  change (star (U : Op ι)) * ((U : Op ι) * X * star (U : Op ι)) * (U : Op ι) = X
  rw [← mul_assoc,← mul_assoc,show star (U : Op ι) * (U : Op ι) = 1 from U.property.1,one_mul,
    mul_assoc,show star (U : Op ι) * (U : Op ι) = 1 from U.property.1,mul_one]

theorem rotate_lip (U V : Matrix.unitaryGroup ι ℂ) {X : Op ι} (hx : HC X) :
    ‖rotate U X - rotate V X‖ ≤ 2 * ‖(U : Op ι) - (V : Op ι)‖ := by
  have he : rotate U X - rotate V X =
      (star ((U : Op ι)-(V : Op ι)) * X) * (U : Op ι) +
        star (V : Op ι) * (X*((U : Op ι)-(V : Op ι))) := by
    simp only [rotate,Unitary.conjStarAlgAut_star_apply,star_sub,sub_mul,mul_sub,star_star,
      Unitary.coe_star,mul_assoc]
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  rw [CStarRing.norm_mul_coe_unitary,show star (V : Op ι) = ((star V : unitary (Op ι)) : Op ι) from rfl, CStarRing.norm_coe_unitary_mul (star V)]
  refine (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_
  rw [norm_star,two_mul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hx.2)
    (mul_le_of_le_one_left (norm_nonneg _) hx.2)

def onSheet (U : Matrix.unitaryGroup ι ℂ) (V : τ → Op ι) (X : Op ι) :=
  rotate (star U) (pull V (rotate U X))

theorem sheet_pull (U : Matrix.unitaryGroup ι ℂ) (V : τ → Op ι) (X : Op ι) :
    onSheet U V X = pull (fun j => rotate (star U) (V j)) X := by
  have hh : rotate (star U) (rotate U X) = X := by simpa using unrotate_left (star U) X
  simp only [onSheet,pull,map_sum,map_mul,← Matrix.star_eq_conjTranspose,map_star,hh]

theorem sheet_lip {U F : Matrix.unitaryGroup ι ℂ} {V : τ → Op ι} (hv : pull V 1 ≤ 1)
    {δ : ℝ} (hd : ‖(U : Op ι) - (F : Op ι)‖ ≤ δ) {X : Op ι} (hx : HC X) :
    ‖onSheet U V X - onSheet F V X‖ ≤ 4*δ := by
  have he := rotate_lip (star U) (star F) (pull_HC _ hv (rotate_HC U hx))
  change _ ≤ 2 * ‖star (U : Op ι) - star (F : Op ι)‖ at he
  rw [← star_sub,norm_star] at he
  have h1 := (pull_norm _ hv _).trans (rotate_lip U F hx)
  rw [pull_subtract] at h1
  let Y := rotate (star F) (pull V (rotate U X))
  have h2 : ‖Y - onSheet F V X‖ ≤ 2 * ‖(U : Op ι) - (F : Op ι)‖ := by
    unfold Y onSheet
    rw [← map_sub,rotate_norm]
    exact h1
  apply (norm_sub_le_norm_sub_add_norm_sub _ Y _).trans
  exact (add_le_add he h2).trans (by linarith)

theorem onSheet_HC (U : Matrix.unitaryGroup ι ℂ) {V : τ → Op ι} (hv : pull V 1 ≤ 1)
    {X : Op ι} (hx : HC X) : HC (onSheet U V X) :=
  rotate_HC _ (pull_HC _ hv (rotate_HC _ hx))


end TwoD.B
