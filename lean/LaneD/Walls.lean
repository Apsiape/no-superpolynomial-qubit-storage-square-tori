import LaneD.Frames
import LaneB.ExchangeKick
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {K X Y : Op ι} {Q : Op (ι × κ)} {z : ℂ} {p q M N : ℝ}

open Real
variable [Nonempty ι] {H J V : Op ι} {s t : ℝ}

theorem wall_left (h : Corridor H K V s M) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖kick H s (leftFlow (genA K V) t)‖ ≤ wall s M := by
  apply corridor_bound h ht ⟨le_rfl,zero_le_one⟩
  rw [zero_smul,add_zero]
  exact frame_left h.pos h.localV (genA_cont h.base h.term)
    (fun _ ht' => corridor_A h ht') h.cost (mul_nonneg h.cost kernelPair_nn) ht

theorem wall_left_inv (h : Corridor H K V s M) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖kick H s ((leftFlow (genA K V) t)⁻¹)‖ ≤ wall s M := by
  apply corridor_bound h ⟨le_rfl,zero_le_one⟩ ht
  rw [zero_smul,add_zero]
  exact left_framed_inverse h.pos h.localV (genA_cont h.base h.term)
    (fun _ ht' => corridor_A h ht') h.cost (mul_nonneg h.cost kernelPair_nn) ht

theorem wall_right (h : Corridor H K V s M) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖kick H s (rightFlow (genB K V) t)‖ ≤ wall s M := by
  apply corridor_bound h ⟨le_rfl,zero_le_one⟩ ht
  rw [zero_smul,add_zero]
  exact frame_right h.pos h.localV (genB_cont h.base h.term)
    (fun _ ht' => corridor_B h ht') h.cost (mul_nonneg h.cost kernelPair_nn) ht

theorem wall_right_inv (h : Corridor H K V s M) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖kick H s ((rightFlow (genB K V) t)⁻¹)‖ ≤ wall s M := by
  apply corridor_bound h ht ⟨le_rfl,zero_le_one⟩
  rw [zero_smul,add_zero]
  exact right_framed_inverse h.pos h.localV (genB_cont h.base h.term)
    (fun _ ht' => corridor_B h ht') h.cost (mul_nonneg h.cost kernelPair_nn) ht

theorem wall_norm (h : Corridor H K V s M) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖rightFlow (genB K V) t‖ ≤ wall s M ∧ ‖(rightFlow (genB K V) t)⁻¹‖ ≤ wall s M := by
  have h' : Corridor H K V 0 M :=
    ⟨h.full,h.base,h.term,le_rfl,h.cost,
      fun u hu v hv => h.localV u hu v ⟨hv.1,hv.2.trans h.pos⟩,
      fun u hu v hv => h.there u hu v ⟨hv.1,hv.2.trans h.pos⟩,
      fun u hu v hv => h.back u hu v ⟨hv.1,hv.2.trans h.pos⟩⟩
  have he : wall 0 M ≤ wall s M := by
    simp only [wall,← Real.exp_add,Real.exp_le_exp]
    nlinarith [mul_nonneg h.pos h.cost]
  have hz (X : Op ι) : kick H 0 X = X := by
    rw [← move_real,Complex.ofReal_zero,move_zero]
  simpa only [hz] using And.intro ((wall_right h' ht).trans he) ((wall_right_inv h' ht).trans he)

theorem wall_echo (h : Corridor H K V s M) (ht : t ∈ Icc (0:ℝ) 1) (u : ℝ) :
    ‖kick H s (echo H (K+t • V) u)‖ ≤ wall s M ∧
    ‖kick H s (echo (K+t • V) H u)‖ ≤ wall s M := by
  have h1 : ‖kick H s (B.wave (K+t • V) u)‖ ≤ wall s M := by
    apply corridor_bound h ht ht
    change ‖kick _ _ _‖ ≤ _
    rw [kick_wave]
    exact (unitary_bound (wave_unitary (segment_herm h.base h.term _) _)).trans
      (Real.one_le_exp_iff.mpr (add_nonneg (mul_nonneg h.pos h.cost)
        (mul_nonneg h.cost kernelPair_nn)))
  have h2 : ‖kick H s (B.wave (K+t • V) (-u))‖ ≤ wall s M := by
    apply corridor_bound h ht ht
    change ‖kick _ _ _‖ ≤ _
    rw [kick_wave]
    exact (unitary_bound (wave_unitary (segment_herm h.base h.term _) _)).trans
      (Real.one_le_exp_iff.mpr (add_nonneg (mul_nonneg h.pos h.cost)
        (mul_nonneg h.cost kernelPair_nn)))
  simp only [echo,kick_product,kick_wave]
  exact ⟨(norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (unitary_bound (wave_unitary h.full _))).trans h1),
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (unitary_bound (wave_unitary h.full _))).trans h2)⟩

end TwoD.D
