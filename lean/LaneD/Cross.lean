import LaneD.Haar
import LaneD.Rates
import LaneA.Jump
import LaneA.Weight
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 450000

def crossOp {H : Op ι} (hh : H.IsHermitian) (β : ℝ) (J K X : Op ι) : Op ι :=
  A.coherent hh β X (Jᴴ * K) +
    (Jᴴ * X * K - (2 : ℂ)⁻¹ • (Jᴴ * K * X + X * (Jᴴ * K)))

def cross {H : Op ι} (hh : H.IsHermitian) (β : ℝ) (J K X : Op ι) : ℂ :=
  A.negativeTest (G β H) X (crossOp hh β J K X)

theorem cross_expansion {H : Op ι} (hh : H.IsHermitian) (β : ℝ) (Y X : Op ι) (f : ℝ → ℂ) :
    A.pairedMode β H (adCalc H f Y) X X 0 =
      ∑ w ∈ energyGaps H, ∑ v ∈ energyGaps H,
        (star (f w) * f v) * cross hh β (component H w Y) (component H v Y) X := by
  rw [A.paired_eq hh,calc_components hh]
  simp only [cross,crossOp,dissipator,conjTranspose_sum,conjTranspose_smul,
    Matrix.sum_mul,Matrix.mul_sum,map_sum,Finset.smul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,map_smul,map_add,map_sub,smul_eq_mul]
  ring

theorem tan_move {H : Op ι} (hh : H.IsHermitian) (β : ℝ) (z : ℂ) (X : Op ι) :
    A.move H z (A.tanMap β H X) = A.tanMap β H (A.move H z X) := by
  apply A.rotate_injective hh.eigenvectorUnitary
  ext i j
  rw [A.tanMap,A.tanMap,A.rotate_move hh,A.rotate_calc hh,A.rotate_calc hh,A.rotate_move hh]
  ring

theorem cross_move {H : Op ι} (hh : H.IsHermitian) (β : ℝ) (J K X : Op ι) (t : ℝ) :
    cross hh β (rotation H t J) (rotation H t K) (rotation H t X) = cross hh β J K X := by
  let z := Complex.I * t
  have hs (Y : Op ι) : (A.move H z Y)ᴴ = A.move H z Yᴴ := by
    simp [A.move_star hh,z]
  have he (B D Z : Op ι) : A.coherent hh β Z (Bᴴ*D) =
      Complex.I • bracket ((Complex.I/2) • A.tanMap β H (Bᴴ*D)) Z := rfl
  have hc : crossOp hh β (rotation H t J) (rotation H t K) (rotation H t X) =
      A.move H z (crossOp hh β J K X) := by
    simp only [crossOp,he]
    simp only [bracket,rot_apply,A.move_sum,A.move_sub,A.move_scale,A.move_mul,
      tan_move hh,show Complex.I * t = z from rfl,hs]
  change -kms (G β H) _ _ = -kms (G β H) X (crossOp hh β J K X)
  rw [hc,rot_apply,kms,kms,← A.move_trace H (G β H * Xᴴ * G β H * crossOp hh β J K X) z]
  simp only [A.move_mul,A.move_G,show Complex.I * t = z from rfl,hs]

theorem cross_scale {H : Op ι} (hh : H.IsHermitian) (β : ℝ) (J K X : Op ι) (c d : ℂ) :
    cross hh β (c • J) (d • K) X = (star c * d) * cross hh β J K X := by
  simp only [cross,crossOp,conjTranspose_smul,smul_mul_assoc,mul_smul_comm,map_smul,
    map_add,map_sub,smul_eq_mul]
  ring

end TwoD.D
