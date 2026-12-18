import LaneA.Weight
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 450000

/-- Twisted commutator at a fixed power. Q is the state power. -/
def err (K : Op ι) (z : ℂ) (Q X : Op ι) := X * Q - Q * A.move K z X

theorem err_product (K : Op ι) (z : ℂ) (Q X Y : Op ι) :
    err K z Q (X*Y) = X * err K z Q Y + err K z Q X * A.move K z Y := by
  rw [err,A.move_mul,err,err]
  noncomm_ring

/-- Prefixes enter only once. The seminorm interface allows a changing Schatten exponent. -/
theorem err_path (K : Op ι) (z : ℂ) (Q : Op ι) (p : Op ι → ℝ)
    (pz : p 0 = 0) (pa : ∀ A B, p (A+B) ≤ p A + p B)
    (pr : ∀ A B, p (A*B) ≤ p A * ‖B‖)
    (pu : ∀ U : Matrix.unitaryGroup ι ℂ, ∀ X, p ((U : Op ι) * X) = p X)
    (U : ℕ → Matrix.unitaryGroup ι ℂ) (Y : ℕ → Op ι)
    (hy : Y 0 = 1) (hs : ∀ n, Y (n+1) = (U n : Op ι) * Y n) (n : ℕ) :
    p (err K z Q (Y n)) ≤
    ∑ j ∈ Finset.range n, p (err K z Q (U j)) * ‖A.move K z (Y j)‖ := by
  induction n with
  | zero => simp [hy,err,A.move_one,pz]
  | succ n ih =>
    rw [hs,err_product,Finset.sum_range_succ]
    apply (pa _ _).trans
    rw [pu]
    exact add_le_add ih (pr _ _)

theorem err_path_hs (K : Op ι) (z : ℂ) (Q : Op ι)
    (U : ℕ → Matrix.unitaryGroup ι ℂ) (Y : ℕ → Op ι)
    (hy : Y 0 = 1) (hstep : ∀ n, Y (n+1) = (U n : Op ι) * Y n) (n : ℕ) :
    hs (err K z Q (Y n)) ≤
    ∑ j ∈ Finset.range n, hs (err K z Q (U j)) * ‖A.move K z (Y j)‖ :=
  err_path K z Q hs (by rw [← vecHS_norm,map_zero,norm_zero]) hs_add hs_right hs_unitary_left
    U Y hy hstep n

/-- The extra half turn from the cut factorisation. R is the inverse right filter. -/
theorem extra {K G₀ S U F R : Op ι} (hu : Uᴴ * U = 1) (hf : F * R = 1)
    (hcut : ce K (-(1/2)) = U * G₀ * F) (hs : Commute S G₀) :
    A.move K (1/2) (U * S * Uᴴ) = R * S * F := by
  have hw : U * S * Uᴴ * ce K (-(1/2)) = ce K (-(1/2)) * (R * S * F) := by
    rw [hcut]
    simp only [mul_assoc]
    rw [← mul_assoc Uᴴ,hu,one_mul,← mul_assoc F R,hf,one_mul,← mul_assoc S G₀,
      hs.eq,mul_assoc]
  rw [A.move,mul_assoc,hw,← mul_assoc,← ce_add,add_neg_cancel,ce_zero,one_mul]

theorem remove_filters {K S U F R : Op ι} (hu : Uᴴ * U = 1) (hf : F * R = 1)
    (hw : A.move K (1/2) (U * S * Uᴴ) = R * S * F) (Q : Op ι) :
    bracket S (Uᴴ * Q * R) = Uᴴ * err K (1/2) Q (U * S * Uᴴ) * R := by
  rw [bracket,err,hw,mul_sub,sub_mul]
  simp only [mul_assoc]
  rw [← mul_assoc Uᴴ U,hu,one_mul,hf,mul_one]

end TwoD.D
