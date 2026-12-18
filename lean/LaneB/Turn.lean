import LaneB.Wave
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

def modes (e : ι → ℝ) (t : ℝ) (X : Op ι) : Op ι :=
  Matrix.of fun i j => Complex.exp (Complex.I * t * (↑(e i - e j) : ℂ)) * X i j

theorem modes_eq (e : ι → ℝ) (t : ℝ) (X : Op ι) :
    modes e t X =
    (diagonal fun i => Complex.exp (t * Complex.I * e i)) * X *
      (diagonal fun i => Complex.exp ((↑(-t) : ℂ) * Complex.I * e i)) := by
  ext i j
  rw [modes, of_apply, mul_diagonal, diagonal_mul, mul_right_comm _ (X i j), ← Complex.exp_add,
    Complex.ofReal_sub, Complex.ofReal_neg]
  have he : Complex.I * t * (e i - (e j : ℂ)) =
      t * Complex.I * e i + - (t : ℂ) * Complex.I * e j := by ring
  rw [he]

theorem undo_rotate (U : Matrix.unitaryGroup ι ℂ) (Y : Op ι) :
    rotate U ((U : Op ι) * Y * (U : Op ι)ᴴ) = Y := by
  rw [rotate,Unitary.conjStarAlgAut_star_apply,Matrix.star_eq_conjTranspose,
    ← mul_assoc, ← mul_assoc, show (U : Op ι)ᴴ * (U : Op ι) = 1 from U.property.1,
    one_mul,mul_assoc,show (U : Op ι)ᴴ * (U : Op ι) = 1 from U.property.1,mul_one]

theorem turn_rotate {H : Op ι} (h : H.IsHermitian) (hn : H ≠ 0) (X : Op ι) (t : ℝ) :
    rotate h.eigenvectorUnitary (turn H t X) =
      modes h.eigenvalues t (rotate h.eigenvectorUnitary X) := by
  let U := h.eigenvectorUnitary
  have e : turn H t X = (U : Op ι) * modes h.eigenvalues t (rotate U X) * (U : Op ι)ᴴ := by
    rw [turn,adCalc,ite_eq_right hn,dite_eq_left h]
    rw [rotate,Unitary.conjStarAlgAut_star_apply,Matrix.star_eq_conjTranspose]
    rfl
  rw [e,undo_rotate]

theorem evolve_rotate {H : Op ι} (h : H.IsHermitian) (X : Op ι) (t : ℝ) :
    rotate h.eigenvectorUnitary (evolve H X t) =
      modes h.eigenvalues t (rotate h.eigenvectorUnitary X) := by
  rw [evolve,map_mul,map_mul,wave_diag h,wave_diag h,modes_eq]

theorem turn_evolve {H : Op ι} (h : H.IsHermitian) (X : Op ι) (t : ℝ) :
    turn H t X = evolve H X t := by
  by_cases hn : H = 0
  · subst H
    simp [turn,adCalc,evolve,wave,NormedSpace.exp_zero]
  exact (rotate h.eigenvectorUnitary).injective ((turn_rotate h hn X t).trans
    (evolve_rotate h X t).symm)

end TwoD.B
