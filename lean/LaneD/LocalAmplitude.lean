import LaneD.SwapSlice
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

def Outside (P : Finset S) (Z : Op (Config d × κ)) : Prop :=
  ∀ A : Alg d, Supported d P A → Commute (liftR κ A) Z

def OpenPatch (P : Finset S) (U G₀ F : Alg d) (X : Op (Config d × κ)) : Prop :=
  ∃ Z, Outside (d := d) P Z ∧ X = liftR κ U * (liftR κ G₀ * Z) * liftR κ F

theorem contract_bound {g : Op κ} (ht : trace (gᴴ*g) = 1) (D : Op ι)
    (S : Op (ι × κ)) (hu : S ∈ unitary _) (hsq : S*S = 1) :
    let V := contractOut g (S * (D ⊗ₖ g) * S)
    hs V ≤ hs D ∧ hs (D - V) ≤ hs (bracket S (D ⊗ₖ g)) := by
  intro V
  have hg : hs g = 1 := by rw [hs,hsSq,ht,Complex.one_re,Real.sqrt_one]
  have ht' (X : Op (ι × κ)) : hs (contractOut g X) ≤ hs X :=
    compress_hs (Equiv.prodComm κ ι) hg X
  let T : Matrix.unitaryGroup (ι × κ) ℂ := ⟨_,hu⟩
  constructor
  · apply (ht' _).trans
    rw [hs_unitary_right T,hs_unitary_left T,hs_tensor,hg,mul_one]
  · have h := ht' (S*(D ⊗ₖ g)*S - D ⊗ₖ g)
    rw [slice_sub,slice_self ht] at h
    rw [← vecHS_norm,map_sub,norm_sub_rev,← map_sub,vecHS_norm]
    apply h.trans
    rw [show S*(D ⊗ₖ g)*S - D ⊗ₖ g = bracket S (D ⊗ₖ g)*S by
      rw [bracket,sub_mul,mul_assoc (D ⊗ₖ g),hsq,mul_one],hs_unitary_right T]

theorem commute_duplicate {P : Finset S} {h : Interaction d}
    (hd : Divides h P) (β : ℝ) :
    let g := G 1 (β • energy h)
    Commute (weave κ (siteSwap d P)) (liftR κ g ⊗ₖ g) := by
  intro g
  have he : Commute (siteSwap d P) (g ⊗ₖ g) := by
    have hu := exchange_G P (both (β • energy h)) 1
    rw [swap_fixed hd,both_G (scaled_herm (energy_hermitian _) β)] at hu
    change g ⊗ₖ g = siteSwap d P * (g ⊗ₖ g) * siteSwap d P at hu
    change _ * _ = _ * _
    conv_rhs => lhs;rw [hu]
    rw [mul_assoc,exchange_sq,mul_one]
  rw [← weave_tensor]
  change _ * _ = _ * _
  rw [weave,weave,← lay_mul,← lay_mul,he.eq]

theorem after_swap {P : Finset S} {h : Interaction d} (hd : Divides h P)
    (β : ℝ) (D : Op (Config d × κ)) :
    let g := G 1 (β • energy h)
    let U := weave κ (siteSwap d P)
    ∃ Z : Op (Config d × κ), Outside (d := d) P Z ∧
      contractOut g (U * (D ⊗ₖ g) * U) = liftR κ g * Z := by
  intro g U
  let _ := config_ne d
  have hg : IsUnit g := (G_pd (scaled_herm (energy_hermitian h) β) 1).isUnit
  let B := liftR κ g⁻¹ * D
  let W := (1:Op (Config d × κ)) ⊗ₖ g
  let Y := U * liftR (Config d) B * U
  refine ⟨contractOut g (W*Y),fun A ha => slice_comm (Commute.mul_right ?_
    (shifted_comm ha B)),?_⟩
  · change (liftR κ A ⊗ₖ (1:Alg d)) * ((1:Op (Config d × κ)) ⊗ₖ g) =
      ((1:Op (Config d × κ)) ⊗ₖ g) * (liftR κ A ⊗ₖ (1:Alg d))
    rw [← mul_kronecker_mul,← mul_kronecker_mul,mul_one,one_mul,mul_one,one_mul]
  · have he : D ⊗ₖ g = (liftR κ g ⊗ₖ g) * liftR (Config d) B := by
      change _ = _ * (B ⊗ₖ (1:Alg d))
      rw [← mul_kronecker_mul,mul_one,show liftR κ g * B = D by
        unfold B;rw [← mul_assoc,← lift_mul,inv_r hg,TwoD.B.lift_one,one_mul]]
    have hf : liftR κ g ⊗ₖ g = liftR (Config d) (liftR κ g) * W := by
      change _ = (liftR κ g ⊗ₖ (1:Alg d)) * ((1:Op (Config d × κ)) ⊗ₖ g)
      rw [← mul_kronecker_mul,mul_one,one_mul]
    have hu : Commute U (liftR κ g ⊗ₖ g) := commute_duplicate hd β
    rw [he,← mul_assoc U,hu.eq,hf,← slice_left]
    simp only [Y,mul_assoc]

end TwoD.D
