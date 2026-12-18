import LaneB.CutFlow
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

theorem reflect_flow {H : ℝ → Op ι} (hh : Continuous H) (t : ℝ) :
    rightFlow H t = leftFlow (fun s => H (t-s)) t := by
  let J := fun s => H (t-s)
  have hj : Continuous J := hh.comp (continuous_const.sub continuous_id)
  have he (s : ℝ) :
      HasDerivAt (fun v => rightFlow H (t-v) * leftFlow J v) 0 s := by
    have h := (right_deriv hh (t-s)).scomp s ((hasDerivAt_id' s).const_sub t)
    convert! h.mul (left_deriv hj s) using 1
    simp [Function.comp,J,mul_assoc]
  have e := at_zero_of_const he t
  rw [sub_self,right_zero,one_mul,sub_zero,left_zero,mul_one] at e
  exact e.symm

def transported (H : ℝ → Op ι) (X : Op ι) (t : ℝ) :=
  leftFlow H t * X * (leftFlow H t)⁻¹

theorem transported_deriv {H : ℝ → Op ι} (hh : Continuous H) (X : Op ι) (t : ℝ) :
    HasDerivAt (transported H X) (bracket (H t) (transported H X t)) t := by
  unfold transported
  simp_rw [left_inv hh]
  convert! ((left_deriv hh t).mul_const X).mul (right_deriv hh.neg t) using 1
  simp only [Pi.neg_apply,bracket]
  noncomm_ring

theorem transported_zero (H : ℝ → Op ι) (X : Op ι) : transported H X 0 = X := by
  simp [transported,left_zero]

theorem transported_cont {H : ℝ → Op ι} (hh : Continuous H) (X : Op ι) :
    Continuous (transported H X) :=
  continuous_iff_continuousAt.mpr fun t => (transported_deriv hh X t).continuousAt

theorem support_cs (n : ℕ) (w u v : Fin n → ℝ) (q : ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * Real.exp (q*(u i + v i)))^2 ≤
    (∑ i, w i * Real.exp (2*q*u i)) * (∑ i, w i * Real.exp (2*q*v i)) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i _; exact mul_nonneg (hw i) (Real.exp_pos _).le
  · intro i _; exact mul_nonneg (hw i) (Real.exp_pos _).le
  · intro i _
    rw [mul_pow,← Real.exp_nat_mul,mul_mul_mul_comm,← Real.exp_add,← pow_two]
    apply le_of_eq
    push_cast
    congr 2
    ring

end TwoD.B
