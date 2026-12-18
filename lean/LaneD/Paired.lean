import LaneD.PartialSwap
import LaneB.CoastBasis
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {K X Y : Op ι} {Q : Op (ι × κ)} {z : ℂ} {p q M N : ℝ}

theorem combined_move (H K X Y : Op ι) (z : ℂ) :
    move (combined H K) z (X ⊗ₖ Y) = move H z X ⊗ₖ move K z Y := by
  rw [move,combined_ce,combined_ce,← mul_kronecker_mul,← mul_kronecker_mul,move,move]

theorem combined_boltz (H : Op ι) (K : Op κ) (t : ℝ) :
    boltz t (combined H K) = boltz t H ⊗ₖ boltz t K := by
  simpa only [ce_real,neg_neg] using combined_ce H K ((-t:ℝ):ℂ)

theorem combined_ratio (H K : Op ι) (V : Op κ) (s : ℝ) :
    ratioFlow (combined H V) (combined K V) s = liftR κ (ratioFlow H K s) := by
  rw [ratioFlow,combined_boltz,combined_boltz,← mul_kronecker_mul,boltz_pair',ratioFlow,liftR]

def interleave (ι κ : Type) : ((ι × κ) × ι) ≃ ((ι × ι) × κ) :=
  ⟨fun x => ((x.1.1,x.2),x.1.2),fun x => ((x.1.1,x.2),x.1.2),fun _ => rfl,fun _ => rfl⟩

def weave (κ : Type) [Fintype κ] [DecidableEq κ] (X : Op (ι × ι)) :=
  lay (interleave ι κ) X

def big (κ : Type) [Fintype κ] [DecidableEq κ] (H K : Op ι) :=
  combined (liftR κ H) K

def up (κ : Type) [Fintype κ] [DecidableEq κ] (X : Op ι) := liftR ι (liftR κ X)

theorem weave_tensor (X Y : Op ι) : weave κ (X ⊗ₖ Y) = liftR κ X ⊗ₖ Y := by
  ext i j
  change X i.1.1 j.1.1 * Y i.2 j.2 * (1:Op κ) i.1.2 j.1.2 =
    X i.1.1 j.1.1 * (1:Op κ) i.1.2 j.1.2 * Y i.2 j.2
  ring

theorem weave_sum {α : Type} [Fintype α] (f : α → Op (ι × ι)) :
    weave κ (∑ i, f i) = ∑ i, weave κ (f i) := by
  ext i j
  simp only [weave,lay,inBasis,liftR,submatrix_apply,kroneckerMap_apply,
    Matrix.sum_apply,Finset.sum_mul]

theorem weave_combined (H K : Op ι) : weave κ (combined H K) = big κ H K := by
  change weave κ ((H ⊗ₖ (1:Op ι)) + ((1:Op ι) ⊗ₖ K)) = _
  rw [weave,lay_add]
  change weave κ (H ⊗ₖ (1:Op ι)) + weave κ ((1:Op ι) ⊗ₖ K) = _
  rw [weave_tensor,weave_tensor,B.lift_one]
  rfl

theorem weave_unitary {S : Op (ι × ι)} (hs : S ∈ unitary (Op (ι × ι))) :
    weave κ S ∈ unitary _ := by
  have h1 : Sᴴ*S = 1 := hs.1
  have h2 : S*Sᴴ = 1 := hs.2
  constructor <;> rw [star_eq_conjTranspose,weave,← lay_adj,← lay_mul]
  · rw [h1,lay_one]
  · rw [h2,lay_one]

theorem weave_kick (H K : Op ι) (X : Op (ι × ι)) (s : ℝ) [Nonempty κ] :
    ‖kick (big κ H K) s (weave κ X)‖ = ‖kick (combined H K) s X‖ := by
  rw [← weave_combined,kick,kick,weave,weave,← lay_boltz,← lay_boltz,← lay_mul,← lay_mul,lay_norm]

theorem big_herm {H : Op ι} (hh : H.IsHermitian) (hk : K.IsHermitian) :
    (big κ H K).IsHermitian := combined_herm (lift_herm hh) hk

theorem up_move (H K X : Op ι) (z : ℂ) :
    move (big κ H K) z (up κ X) = up κ (move H z X) := by
  change move (combined _ K) z (liftR κ X ⊗ₖ (1:Op ι)) = _
  rw [move,combined_ce,combined_ce,← mul_kronecker_mul,← mul_kronecker_mul,mul_one,
    ← ce_add,add_neg_cancel,ce_zero,← lift_ce,← lift_ce,← lift_mul,← lift_mul]
  rfl

theorem up_kick (H K X : Op ι) (s : ℝ) :
    ‖kick (big κ H K) s (up κ X)‖ ≤ ‖kick H s X‖ := by
  rw [← move_real,up_move,move_real]
  exact (lift_norm _).trans (lift_norm _)

end TwoD.D
