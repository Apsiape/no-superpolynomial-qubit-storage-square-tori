import LaneB.StateMetric
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


theorem hsSq_weight (W X : Op ι) : hsSq (X*W) = mass ((Xᴴ*X)*(W*Wᴴ)) := by
  rw [hsSq,conjTranspose_mul,mass,mul_assoc,← mul_assoc Xᴴ,trace_mul_comm Wᴴ,
    mul_assoc]

theorem islands_entry (P : Op ι →ₗ[ℂ] Op ι) (W : Op ι) (ε : ℝ)
    (hk : ∀ X, lePSD ((P X)ᴴ * P X) (P (Xᴴ * X)))
    (ht : ∀ A, A.PosSemidef → (trace (W*Wᴴ*P A)).re ≤ (1+ε)*(trace (W*Wᴴ*A)).re)
    (X : Op ι) : hsSq (P X * W) ≤ (1+ε)*hsSq (X*W) := by
  rw [hsSq_weight,hsSq_weight]
  apply (mass_mul_mono (psd_iff.mp (hk X)) (posSemidef_self_mul_conjTranspose W).nonneg).trans
  rw [mass,trace_mul_comm,mass,trace_mul_comm (Xᴴ*X)]
  exact ht _ (posSemidef_conjTranspose_mul_self X)

theorem pull_right {τ : Type} [Fintype τ] (V : τ → Matrix κ ι ℂ)
    (hV : pull V 1 ≤ 1) (W : Op ι) (T : Op κ) (hw : pushState V (W*Wᴴ) = T*Tᴴ)
    (X : Op κ) : rightNorm W (pull V X) ≤ rightNorm T X := by
  apply Real.sqrt_le_sqrt
  rw [hsSq_weight,hsSq_weight,← hw]
  apply (mass_mul_mono (kadison V hV X) (posSemidef_self_mul_conjTranspose W).nonneg).trans
  rw [mass,mass,trace_mul_comm,trace_mul_comm (Xᴴ*X),pull_dual]

def expect (W : Op κ) (X : Op (ι × κ)) := pull (colFamily ((1 : Op ι) ⊗ₖ W)) X

theorem expect_apply (W : Op κ) (X : Op (ι × κ)) :
    expect W X = trOut (((1 : Op ι) ⊗ₖ W)ᴴ * X * ((1 : Op ι) ⊗ₖ W)) :=
  (column_pull _ _).symm

theorem expect_lift (W : Op κ) (X : Op ι) (ht : trace (Wᴴ*W) = 1) :
    expect W (liftR κ X) = X := by
  rw [expect_apply,liftR,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
    ← mul_kronecker_mul,one_mul,mul_one,mul_one]
  ext i j
  simp only [trOut,of_apply,kroneckerMap_apply,← Finset.mul_sum]
  change X i j * trace (Wᴴ*W) = _
  rw [ht,mul_one]

theorem expect_one (W : Op κ) (ht : trace (Wᴴ*W) = 1) :
    expect W (1 : Op (ι × κ)) = 1 := by rw [← lift_one,expect_lift _ _ ht]

theorem expect_contract (W : Op κ) (T : Op ι) (ht : trace (Wᴴ*W) = 1) (X : Op (ι × κ)) :
    rightNorm T (expect W X) ≤ rightNorm (T ⊗ₖ W) X := by
  refine pull_right _ (expect_one W ht).le _ _ ?_ _
  rw [column_push,amp,liftR,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
    ← mul_kronecker_mul,one_mul,mul_one,mul_one,conjTranspose_kronecker,← mul_kronecker_mul]

theorem expect_sub (W : Op κ) (X Y : Op (ι × κ)) :
    expect W (X-Y) = expect W X - expect W Y := by
  simp only [expect,pull,Matrix.mul_sub,Matrix.sub_mul,Finset.sum_sub_distrib]

theorem expect_commute (W : Op κ) (X : Op (ι × κ)) (A : Op ι)
    (h : Commute X (liftR κ A)) : Commute (expect W X) A := by
  have hc (T : Op κ) : Commute ((1 : Op ι) ⊗ₖ T) (liftR κ A) := by
    show _ * _ = _ * _
    rw [liftR,← mul_kronecker_mul,← mul_kronecker_mul,one_mul,mul_one,one_mul,mul_one]
  have hg : Commute ((1 : Op ι) ⊗ₖ W)ᴴ (liftR κ A) := by
    rw [conjTranspose_kronecker,conjTranspose_one]
    exact hc _
  show _ * _ = _ * _
  rw [expect_apply,← trOut_right,← trOut_left]
  exact congrArg trOut (((hg.mul_left h).mul_left (hc W)).eq)


end TwoD.B
