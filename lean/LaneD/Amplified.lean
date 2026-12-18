import LaneD.Frozen
import LaneD.Diagonal
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {e : Sites S}
variable {H : Alg e} {β c : ℝ} {conv : Convention} {F : Tests e}

def jointForm (conv : Convention) (β : ℝ) (H : Alg e) (F : Tests e)
    (X : Op (Config e × κ)) :=
  (Fintype.card κ : ℝ)⁻¹ * ∑ i, ∑ j, D conv β H (orthList F) (block X i j)

theorem form_cont (hh : H.IsHermitian) (hb : 0 < β) (conv : Convention) (F : Tests e) :
    Continuous (D conv β H (orthList F)) := by
  have h (X : Alg e) : D conv β H (orthList F) X =
      (∑ x, ∑ j, ∑ w ∈ energyGaps H, ∑ v ∈ energyGaps H,
        coefficient conv β w v *
          cross hh β (component H w (letter F x j)) (component H v (letter F x j)) X).re := by
    rw [D,← Complex.neg_re,ref_test _ _ _ _ _ _ hb hh]
    simp only [jump_expanded hh hb,letter,orthList]
    rfl
  rw [funext h]
  apply Complex.continuous_re.comp
  exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
      continuous_const.mul (cross_cont hh _ _ _)

theorem jointForm_cont (κ : Type) [Fintype κ] [DecidableEq κ]
    (hh : H.IsHermitian) (hb : 0 < β) (conv : Convention) (F : Tests e) :
    Continuous (jointForm (κ := κ) conv β H F) :=
  continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (form_cont hh hb conv F).comp (blockMap i j).continuous)

theorem jointForm_nn (hh : H.IsHermitian) (hb : 0 < β) (conv : Convention) (F : Tests e)
    (X : Op (Config e × κ)) : 0 ≤ jointForm conv β H F X :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    D_nn _ _ _ _ _ hb hh)

theorem G_joint (β : ℝ) (H : Op ι) :
    G 1 (liftR κ (β • H)) = (Real.sqrt (Fintype.card κ))⁻¹ • liftR κ (G β H) := by
  have he (x : ℝ) : boltz x (liftR κ (β • H)) = liftR κ (boltz (β*x) H) := by
    rw [← lift_boltz,boltz,boltz,smul_smul,neg_mul,mul_comm x]
  have hp : partition 1 (liftR κ (β • H)) = partition β H * Fintype.card κ := by
    rw [partition,he,mul_one,liftR,trace_kronecker,trace_one,Complex.mul_re]
    simp [partition]
  rw [G,hp,he,mul_one_div,G,mul_comm (partition _ _),Real.sqrt_mul (Nat.cast_nonneg _),
    mul_inv,liftR,liftR,smul_kronecker,smul_smul]

theorem kms_blocks (W : Op ι) (X Y : Op (ι × κ)) :
    kms ((Real.sqrt (Fintype.card κ))⁻¹ • liftR κ W) X Y =
      (Fintype.card κ : ℝ)⁻¹ • ∑ i, ∑ j, kms W (block X i j) (block Y i j) := by
  have ha (i j : κ) : block Xᴴ i j = (block X j i)ᴴ := rfl
  rw [kms,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul,← mul_inv,
    Real.mul_self_sqrt (Nat.cast_nonneg _),smul_mul_assoc,trace_smul,trace_blocks,Finset.sum_comm]
  simp only [liftR,block_right,block_left,ha,kms]

theorem amplified_floor [Nonempty κ] (hh : H.IsHermitian) (hb : 0 < β)
    {M : Alg e → Alg e} {μ : Measure (Rotations H)} [IsProbabilityMeasure μ]
    (hf : AveragedFloor conv c β H F M μ) (X : Op (Config e × κ)) :
    c * (∫ U, jointForm conv β H F (amplify (rotMap U) X) ∂μ) ≤
      -(kms (G 1 (liftR κ (β • H))) X (amplify M X)).re := by
  let := config_ne e
  let := rotations_compact hh
  let f := fun i j (U : Rotations H) => D conv β H (orthList F) (rotMap U (block X i j))
  have hi (i j : κ) : Integrable (f i j) μ := by
    have hc := (form_cont hh hb conv F).comp
      ((rot_cont H).clm_apply (continuous_const (y := block X i j)))
    exact hc.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hj (i : κ) : Integrable (fun U => ∑ j, f i j U) μ :=
    integrable_finsetSum _ fun j _ => hi i j
  rw [G_joint,kms_blocks,Complex.real_smul,Complex.re_ofReal_mul,← mul_neg]
  simp only [jointForm,block_amplify,integral_const_mul,Complex.re_sum,← Finset.sum_neg_distrib]
  rw [mul_left_comm,integral_finsetSum _ (fun i _ => hj i),Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j),Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => hf (block X i j)

end TwoD.D
