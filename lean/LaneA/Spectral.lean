import Foundation
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.A
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000


/-- Complex-time conjugation, with the real-time line along the imaginary axis. -/
def move (H : Op ι) (z : ℂ) (X : Op ι) := ce H z * X * ce H (-z)

theorem move_zero (H X : Op ι) : move H 0 X = X := by simp [move,ce_zero]
theorem move_mul (H : Op ι) (z : ℂ) (X Y : Op ι) :
    move H z (X*Y) = move H z X * move H z Y := by
  have he : ce H (-z) * ce H z = 1 := by rw [← ce_add,neg_add_cancel,ce_zero]
  simp only [move,mul_assoc]
  rw [← mul_assoc (ce H (-z)) (ce H z),he,one_mul]

theorem move_add (H : Op ι) (z w : ℂ) (X : Op ι) :
    move H (z+w) X = move H z (move H w X) := by
  rw [move,add_comm z w,neg_add,ce_add H (-w),add_comm w z,ce_add]
  simp only [move,mul_assoc]

theorem move_star {H : Op ι} (hh : H.IsHermitian) (z : ℂ) (X : Op ι) :
    (move H z X)ᴴ = move H (-star z) Xᴴ := by
  simp only [move,ce,conjTranspose_mul,← Matrix.exp_conjTranspose,conjTranspose_smul,
    hh.eq,star_neg,neg_neg,mul_assoc]

theorem move_real (H : Op ι) (r : ℝ) (X : Op ι) : move H r X = kick H r X := by
  rw [move,ce_real,← Complex.ofReal_neg,ce_real,neg_neg,kick]

theorem move_G (H : Op ι) (β : ℝ) (z : ℂ) : move H z (G β H) = G β H := by
  rw [G,← neg_neg (β/2),← ce_real,move,mul_smul_comm,smul_mul_assoc,
    ← ce_add,← ce_add,add_comm z,add_assoc,add_neg_cancel,add_zero]

theorem rotate_ce {H : Op ι} (hh : H.IsHermitian) (z : ℂ) :
    rotate hh.eigenvectorUnitary (ce H z) =
      diagonal (fun i => Complex.exp (z * hh.eigenvalues i)) := by
  let U := hh.eigenvectorUnitary
  have hu : IsUnit (U : Op ι) := IsUnit.of_mul_eq_one (U : Op ι)ᴴ U.property.2
  have hU : (U : Op ι)⁻¹ = (U : Op ι)ᴴ := Matrix.inv_eq_left_inv U.property.1
  have hc (A : Op ι) : rotate U (NormedSpace.exp A) = NormedSpace.exp (rotate U A) := by
    have h := Matrix.exp_conj' (U : Op ι) A hu
    rw [hU] at h
    rw [rotate, Unitary.conjStarAlgAut_star_apply, Unitary.conjStarAlgAut_star_apply]
    exact h.symm
  rw [ce,hc,map_smul,rotate_diag hh,realDiag,← diagonal_smul,Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp,Pi.smul_apply,smul_eq_mul,Complex.exp_eq_exp_ℂ]

theorem rotate_calc {H : Op ι} (hh : H.IsHermitian) (f : ℝ → ℂ) (A : Op ι) (i j : ι) :
    rotate hh.eigenvectorUnitary (adCalc H f A) i j =
      f (hh.eigenvalues i-hh.eigenvalues j) * rotate hh.eigenvectorUnitary A i j := by
  by_cases hz : H = 0
  · rw [adCalc,ite_eq_left hz,map_smul,Matrix.smul_apply,smul_eq_mul,hh.eigenvalues_eq_zero_iff.mpr hz]
    simp
  rw [adCalc,ite_eq_right hz,dite_eq_left hh]
  let U := hh.eigenvectorUnitary
  have hu : (U:Op ι)ᴴ * (U:Op ι) = 1 := U.property.1
  have hback (Y : Op ι) : rotate U ((U:Op ι)*Y*(U:Op ι)ᴴ) = Y := by
    rw [rotate,Unitary.conjStarAlgAut_star_apply,star_eq_conjTranspose]
    simp only [mul_assoc,hu,mul_one]
    rw [← mul_assoc,hu,one_mul]
  rw [hback,of_apply,rotate,Unitary.conjStarAlgAut_star_apply,star_eq_conjTranspose]

theorem rotate_move {H : Op ι} (hh : H.IsHermitian) (z : ℂ) (A : Op ι) (i j : ι) :
    rotate hh.eigenvectorUnitary (move H z A) i j =
      Complex.exp (z * ((hh.eigenvalues i-hh.eigenvalues j : ℝ) : ℂ)) *
        rotate hh.eigenvectorUnitary A i j := by
  rw [move,map_mul,map_mul,rotate_ce hh,rotate_ce hh,mul_diagonal,diagonal_mul,
    mul_right_comm,← Complex.exp_add]
  push_cast
  ring_nf

theorem move_calc {H : Op ι} (hh : H.IsHermitian) (z : ℂ) (A : Op ι) :
    move H z A = adCalc H (fun w => Complex.exp (z * w)) A := by
  suffices rotate hh.eigenvectorUnitary (move H z A) = rotate hh.eigenvectorUnitary (adCalc H (fun w => Complex.exp (z * w)) A) from (rotate hh.eigenvectorUnitary).injective this
  ext i j
  rw [rotate_calc hh,rotate_move hh]

theorem turn_eq {H : Op ι} (hh : H.IsHermitian) (t : ℝ) (A : Op ι) :
    turn H t A = move H (Complex.I*t) A := (move_calc hh _ _).symm

theorem turn_star {H : Op ι} (hh : H.IsHermitian) (t : ℝ) (A : Op ι) :
    (turn H t A)ᴴ = turn H t Aᴴ := by
  simp only [turn_eq hh,move_star hh,Complex.star_def,map_mul,Complex.conj_I,Complex.conj_ofReal,
    neg_mul,neg_neg]

end TwoD.A

