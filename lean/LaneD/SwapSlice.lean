import LaneD.ShortSwap
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

def contractOut (g : Op κ) (X : Op (ι × κ)) := compress (Equiv.prodComm κ ι) g X

theorem slice_blocks (g : Op κ) (X : Op (ι × κ)) :
    contractOut g X = ∑ i, ∑ j, gᴴ i j • block X j i := by
  ext a b
  simp only [contractOut,compress,of_apply,trace,diag_apply,mul_apply,Equiv.prodComm_apply,
    Matrix.sum_apply,Matrix.smul_apply,block,smul_eq_mul]
  rfl

theorem slice_left (g : Op κ) (X : Op (ι × κ)) (D : Op ι) :
    contractOut g (liftR κ D * X) = D * contractOut g X := by
  simp only [slice_blocks,Matrix.mul_sum,mul_smul_comm,liftR,block_left]

theorem slice_right (g : Op κ) (X : Op (ι × κ)) (D : Op ι) :
    contractOut g (X * liftR κ D) = contractOut g X * D := by
  simp only [slice_blocks,Matrix.sum_mul,smul_mul_assoc,liftR,block_right]

theorem slice_sub (g : Op κ) (X Y : Op (ι × κ)) :
    contractOut g (X-Y) = contractOut g X - contractOut g Y := by
  have hb (i j : κ) : block (X-Y) i j = block X i j - block Y i j := rfl
  simp only [slice_blocks,hb,smul_sub,Finset.sum_sub_distrib]

theorem slice_self {g : Op κ} (ht : trace (gᴴ*g) = 1) (D : Op ι) :
    contractOut g (D ⊗ₖ g) = D := by
  ext a b
  change trace (gᴴ * Matrix.of fun i j => D a b * g i j) = D a b
  rw [show (Matrix.of fun i j => D a b * g i j) = D a b • g from rfl,
    mul_smul_comm,trace_smul,ht,smul_eq_mul,mul_one]

theorem slice_comm {g : Op κ} {X : Op (ι × κ)} {D : Op ι}
    (h : Commute (liftR κ D) X) : Commute D (contractOut g X) := by
  change _ * _ = _ * _
  rw [← slice_left,← slice_right,h.eq]

theorem exchange_local {A : Alg d} {P : Finset S} (ha : Supported d P A) :
    siteSwap d P * (A ⊗ₖ (1:Alg d)) * siteSwap d P = (1:Alg d) ⊗ₖ A := by
  have he : siteSwap d P * siteSwap d Pᶜ = siteSwap d Finset.univ := by
    rw [exchange_union d disjoint_compl_right,Finset.union_compl]
  have hf : siteSwap d Pᶜ * siteSwap d P = siteSwap d Finset.univ := by
    rw [exchange_union d disjoint_compl_left,Finset.union_comm,Finset.union_compl]
  have hu := (exchange_away ha disjoint_compl_left).1
  have hh := exchange_all d A 1
  conv_lhs at hh =>
    lhs;lhs; rw [← he]
  rw [← hf,mul_assoc (siteSwap d P),hu.eq]
    at hh
  simp only [mul_assoc] at hh
  rw [← mul_assoc (siteSwap d Pᶜ) (siteSwap d Pᶜ),exchange_sq,one_mul] at hh
  simpa only [mul_assoc] using hh

theorem weave_exchange {P : Finset S} {A : Alg d} (ha : Supported d P A) :
    let U := weave κ (siteSwap d P)
    U * up κ A * U = (1:Op (Config d × κ)) ⊗ₖ A := by
  intro U
  have h := congrArg (weave κ) (exchange_local ha)
  simp only [weave,lay_mul] at h
  change U * weave κ (A ⊗ₖ (1:Alg d)) * U = weave κ ((1:Alg d) ⊗ₖ A) at h
  rw [weave_tensor,weave_tensor,B.lift_one] at h
  exact h

theorem weave_sq (d : Sites S) (P : Finset S) :
    weave κ (siteSwap d P) * weave κ (siteSwap d P) = 1 := by
  rw [weave,← lay_mul,exchange_sq,lay_one]

theorem shifted_comm {P : Finset S} {A : Alg d} (ha : Supported d P A)
    (X : Op (Config d × κ)) :
    let U := weave κ (siteSwap d P)
    Commute (up κ A) (U * liftR (Config d) X * U) := by
  intro U
  have h := weave_exchange (κ := κ) ha
  have hu : U*U = 1 := weave_sq d P
  have hr : Commute (U * up κ A * U) (liftR (Config d) X) := by
    rw [h]
    change ((1:Op (Config d × κ)) ⊗ₖ A) * (X ⊗ₖ (1:Alg d)) =
      (X ⊗ₖ (1:Alg d)) * ((1:Op (Config d × κ)) ⊗ₖ A)
    rw [← mul_kronecker_mul,← mul_kronecker_mul,mul_one,one_mul,mul_one,one_mul]
  have he := congrArg (fun Z => U*Z*U) hr.eq
  simp only [mul_assoc] at he
  rw [← mul_assoc U U,hu,one_mul,mul_one] at he
  change _ * _ = _ * _
  simpa only [mul_assoc] using he

end TwoD.D
