import LaneB.Divided
import LaneB.Flow
import Mathlib.Analysis.Calculus.Deriv.Star
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

theorem left_unitary {H : ℝ → Op ι} (h : Continuous H) (hs : ∀ t, (H t)ᴴ = -H t)
    (t : ℝ) : leftFlow H t ∈ Matrix.unitaryGroup ι ℂ := by
  have he (s : ℝ) : HasDerivAt (fun u => (leftFlow H u)ᴴ * leftFlow H u) 0 s := by
    convert! (left_deriv h s).star.mul (left_deriv h s) using 1
    simp [Matrix.star_eq_conjTranspose,hs,mul_assoc]
  have h1 := at_zero_of_const he t
  rw [left_zero,conjTranspose_one,one_mul] at h1
  exact ⟨h1,mul_eq_one_comm.mp h1⟩

theorem cut_unitary {K V : Op ι} (hk : K.IsHermitian) (hv : V.IsHermitian)
    (t : ℝ) : leftFlow (genA K V) t ∈ Matrix.unitaryGroup ι ℂ :=
  left_unitary (genA_cont hk hv) (fun s => cut_skew (segment_herm hk hv s) hv) t

theorem cut_factor {K V : Op ι} (hk : K.IsHermitian) (hv : V.IsHermitian) (t : ℝ) :
    boltz (1/2) (K+t • V) =
      leftFlow (genA K V) t * boltz (1/2) K * rightFlow (genB K V) t := by
  simpa only [zero_smul,add_zero] using
    two_sided (genA_cont hk hv) (genB_cont hk hv) (half_deriv hk hv) t

theorem cut_flow (K V : Op ι) (hk : K.IsHermitian) (hv : V.IsHermitian) :
    ∃ U F : ℝ → Op ι, U 0 = 1 ∧ F 0 = 1 ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1,
      let H := K + s • V
      boltz (1/2) H = U s * boltz (1/2) K * F s ∧
        HasDerivAt U (adCalc H cutA V * U s) s ∧ HasDerivAt F (F s * adCalc H cutB V) s :=
  ⟨_,_,left_zero _,right_zero _,fun s _ =>
    ⟨cut_factor hk hv s,left_deriv (genA_cont hk hv) s,right_deriv (genB_cont hk hv) s⟩⟩

end TwoD.B
