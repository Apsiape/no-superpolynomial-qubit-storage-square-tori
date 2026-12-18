import LaneB.Discard
import LaneB.Refit
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

variable {σ τ υ ρ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    [Fintype υ] [DecidableEq υ] [Fintype ρ] [DecidableEq ρ]

def joinedKraus (V : τ → Matrix κ ι ℂ) (W : υ → Matrix ρ κ ℂ) :=
  fun p : υ × τ => W p.1 * V p.2

theorem joined_pull (V : τ → Matrix κ ι ℂ) (W : υ → Matrix ρ κ ℂ) (X : Op ρ) :
    pull (joinedKraus V W) X = pull V (pull W X) := by
  simp only [joinedKraus,pull,Fintype.sum_prod_type,conjTranspose_mul,
    Matrix.sum_mul,Matrix.mul_sum,Matrix.mul_assoc]
  rw [Finset.sum_comm]

theorem joined_push (V : τ → Matrix κ ι ℂ) (W : υ → Matrix ρ κ ℂ) (X : Op ι) :
    pushState (joinedKraus V W) X = pushState W (pushState V X) := by
  simp only [joinedKraus,pushState,Fintype.sum_prod_type,conjTranspose_mul,
    Matrix.sum_mul,Matrix.mul_sum,Matrix.mul_assoc]

theorem insert_trace (X : Op (ι × σ)) : pull (basisInsert ι) X = trOut X := by
  have h := column_pull (1 : Op (ι × σ)) X
  have e : colFamily (1 : Op (ι × σ)) = basisInsert ι := by
    funext a
    rw [← insert_columns,Matrix.one_mul]
  simpa only [conjTranspose_one,one_mul,mul_one,e] using h.symm

def dropBasis (ι : Type) [DecidableEq ι] (i : σ) := (basisInsert ι i)ᴴ

theorem drop_trace (X : Op (ι × σ)) : pushState (dropBasis ι) X = trOut X := by
  rw [← insert_trace]
  simp only [pushState,dropBasis,conjTranspose_conjTranspose,pull]

theorem drop_tp : pull (dropBasis (σ := σ) ι) 1 = 1 := by
  have h := lifted_push (κ := σ) (1 : Op ι)
  rw [lift_one] at h
  simpa only [pull,pushState,dropBasis,conjTranspose_conjTranspose,mul_one] using h

theorem traced_lift (σ : Type) [Fintype σ] [DecidableEq σ] (A : Op ι) :
    trOut (liftR σ A) = (Fintype.card σ : ℝ) • A := by
  ext i j
  simp [trOut,liftR]

theorem squeeze_channel [Nonempty σ] (E : Channel (ι × σ) (κ × σ)) :
    ∃ Q : Channel ι κ, ∀ X, Q.act X =
      (Fintype.card σ : ℝ)⁻¹ • trOut (E.act (liftR σ X)) := by
  let V := joinedKraus (joinedKraus (basisInsert (κ := σ) ι) E.K) (dropBasis κ)
  have h : 0 < (Fintype.card σ : ℝ) := by positivity
  have hE : pull E.K 1 = 1 := by rw [pull_one,E.tp]
  have ht : pull (scaledFamily (Fintype.card σ : ℝ)⁻¹ V) 1 = 1 := by
    unfold V
    rw [scaled_pull (by positivity),joined_pull,
      drop_tp,joined_pull,hE,insert_trace,← lift_one (κ := σ) (ι := ι),
      traced_lift,smul_smul,inv_mul_cancel₀ h.ne',one_smul]
  refine ⟨asChannel _ ht,fun X => ?_⟩
  rw [asChannel_act,scaled_push (by positivity)]
  unfold V
  rw [joined_push,joined_push,drop_trace,lifted_push]
  rfl


end TwoD.B
