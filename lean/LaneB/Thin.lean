import LaneB.Shrink
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

variable {σ τ υ ρ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    [Fintype υ] [DecidableEq υ] [Fintype ρ] [DecidableEq ρ]

def switchEnd (ι κ σ : Type) : (ι × κ) × σ ≃ (ι × σ) × κ where
  toFun i := ((i.1.1,i.2),i.1.2)
  invFun i := ((i.1.1,i.2),i.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def weave (τ ι κ σ : Type) : ((τ × ι) × κ) × σ ≃ (τ × (ι × σ)) × κ where
  toFun i := ((i.1.1.1,(i.1.1.2,i.2)),i.1.2)
  invFun i := (((i.1.1,i.1.2.1),i.2),i.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def thicken (σ : Type) [DecidableEq σ] (X : Op ((τ × ι) × κ)) :=
  (liftR σ X).submatrix (weave τ ι κ σ).symm (weave τ ι κ σ).symm

def thin (X : Op ((τ × (ι × σ)) × κ)) :=
  (Fintype.card σ : ℝ)⁻¹ • trOut (X.submatrix (weave τ ι κ σ) (weave τ ι κ σ))

theorem thin_thicken [Nonempty σ] (X : Op ((τ × ι) × κ)) : thin (thicken σ X) = X := by
  have ht : (thicken σ X).submatrix (weave τ ι κ σ) (weave τ ι κ σ) = liftR σ X := rfl
  have hp : 0 < (Fintype.card σ : ℝ) := by positivity
  rw [thin,ht,traced_lift,smul_smul,inv_mul_cancel₀ hp.ne',one_smul]

theorem thicken_marginal (σ : Type) [Fintype σ] [DecidableEq σ] (X : Op ((τ × ι) × κ))
    (i j : τ) : subBlock (trOut (thicken σ X)) i j = liftR σ (subBlock (trOut X) i j) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  change (∑ k, X ((i,a),k) ((j,c),k) * (1 : Op σ) b d) =
    (∑ k, X ((i,a),k) ((j,c),k)) * (1 : Op σ) b d
  rw [Finset.sum_mul]

theorem close_rescale {a c : ℝ} {X Y : Op ι} (hc : 0 ≤ c) (h : Close a X Y) :
    Close a (c • X) (c • Y) := by
  simp only [Close,psd_iff] at *
  rw [smul_comm _ c,smul_comm (1+a) c]
  exact ⟨smul_le_smul_of_nonneg_left h.1 hc,smul_le_smul_of_nonneg_left h.2 hc⟩

theorem thin_close {X Y : Op ((τ × (ι × σ)) × κ)} {a : ℝ} (h : Close a X Y) :
    Close a (thin X) (thin Y) := by
  unfold thin
  apply close_rescale (by positivity)
  apply close_trOut
  exact ⟨Matrix.PosSemidef.submatrix h.1 (weave τ ι κ σ),
    Matrix.PosSemidef.submatrix h.2 (weave τ ι κ σ)⟩

theorem thin_recovery [Nonempty σ] (R : Channel (ι × σ) ((ι × σ) × κ)) :
    ∃ Q : Channel ι (ι × κ), ∀ X : Op ((τ × ι) × κ),
      marginalRecover Q X = thin (marginalRecover R (thicken σ X)) := by
  obtain ⟨Q,hQ⟩ := squeeze_channel (refit R (Equiv.refl _) (switchEnd ι κ σ))
  refine ⟨Q,fun X => ?_⟩
  ext ⟨⟨i,a⟩,b⟩ ⟨⟨j,c⟩,d⟩
  let Y := subBlock (trOut X) i j
  have h : (refit R (Equiv.refl _) (switchEnd ι κ σ)).act (liftR σ Y) =
      (R.act (liftR σ Y)).submatrix (switchEnd ι κ σ) (switchEnd ι κ σ) :=
    refit_act R (Equiv.refl _) (switchEnd ι κ σ) (liftR σ Y)
  change Q.act Y (a,b) (c,d) = (Fintype.card σ : ℝ)⁻¹ •
    (∑ z : σ, R.act (subBlock (trOut (thicken σ X)) i j) ((a,z),b) ((c,z),d))
  rw [hQ,h,thicken_marginal]
  rfl

theorem shrink_recovery [Nonempty σ] (X : Op ((τ × ι) × κ)) {a : ℝ}
    (h : ∃ R : Channel (ι × σ) ((ι × σ) × κ),
      Close a (marginalRecover R (thicken σ X)) (thicken σ X)) :
    ∃ Q : Channel ι (ι × κ), Close a (marginalRecover Q X) X := by
  obtain ⟨R,hR⟩ := h
  obtain ⟨Q,hQ⟩ := thin_recovery (τ := τ) R
  refine ⟨Q,?_⟩
  rw [hQ]
  have ht := thin_close hR
  rwa [thin_thicken] at ht

theorem correct_of_padding [Nonempty σ] (v : TwoD.J.Visible) {a : ℝ}
    (u : (Fin v.z × σ) ≃ ι) {X : Op ((Fin v.j × ι) × Fin v.y)}
    (hx : thicken σ v.split = fitMatrix (Equiv.refl _) u (Equiv.refl _) X)
    (h : ∃ R : Channel ι (ι × Fin v.y), Close a (marginalRecover R X) X) :
    TwoD.J.Correct v a := by
  change ∃ R : Channel (Fin v.z) (Fin v.z × Fin v.y), Close a (marginalRecover R v.split) v.split
  apply shrink_recovery (σ := σ)
  obtain ⟨R,hr⟩ := h
  refine ⟨refit R u (Equiv.prodCongr u (Equiv.refl _)),?_⟩
  rw [hx,recover_fit]
  exact fit_close _ _ _ hr


end TwoD.B
