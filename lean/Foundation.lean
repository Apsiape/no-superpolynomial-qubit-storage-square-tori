import Foundation.Support
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


/-- The nonempty proof covers every site algebra. The empty matrix
case also satisfies the estimate in the abstract matrix interface. -/
theorem strip_all (b : Bounds) (K D B : Op ι) (hk : K.IsHermitian)
    (hd : ‖D‖ ≤ 1) (hkick : ‖kick K (s₀ b) D‖ ≤ 2) :
    rightNorm (G 1 K) (B*D) ≤ (2*‖B‖)^(1-alpha b) * (rightNorm (G 1 K) B)^(alpha b) := by
  cases isEmpty_or_nonempty ι with
  | inr h => exact strip_bound b K D B hk hd hkick
  | inl h =>
    have he (A : Op ι) : rightNorm (G 1 K) A = 0 := by
      simp [rightNorm, hs, hs_entries]
    rw [he, he]
    positivity

theorem Nonvacuity : Nonvacuity_statement := line_nonvacuous
theorem Nontriviality : Nontriviality_statement := line_nontrivial

end TwoD
