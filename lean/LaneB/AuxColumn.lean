import LaneB.Auxiliary
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {τ : Type} [Fintype τ] [DecidableEq τ]

def surround (τ : Type) [Fintype τ] [DecidableEq τ] :
    Op (ι × κ) →L[ℂ] Op ((τ × ι) × κ) := LinearMap.toContinuousLinearMap {
  toFun := fun A => unassoc (external τ A)
  map_add' := by intro A B; rw [map_add];rfl
  map_smul' := by intro a A; rw [map_smul];rfl }

theorem unassoc_mul (A B : Op (τ × (ι × κ))) :
    unassoc (A*B) = unassoc A * unassoc B :=
  (Matrix.submatrix_mul_equiv A B (Equiv.prodAssoc τ ι κ)
    (Equiv.prodAssoc τ ι κ) (Equiv.prodAssoc τ ι κ)).symm

theorem unassoc_one : unassoc (1 : Op (τ × (ι × κ))) = 1 := by
  ext ⟨⟨a,i⟩,b⟩ ⟨⟨c,j⟩,k⟩
  simp [unassoc,Matrix.one_apply,and_assoc]

theorem unassoc_adj (A : Op (τ × (ι × κ))) : unassoc Aᴴ = (unassoc A)ᴴ := rfl

theorem surround_one : surround τ (1 : Op (ι × κ)) = 1 := by
  change unassoc (external τ (1 : Op (ι × κ))) = _
  rw [external_one,unassoc_one]

theorem surround_mul (A B : Op (ι × κ)) :
    surround τ (A*B) = surround τ A * surround τ B := by
  change unassoc (external τ (A*B)) = _
  rw [external_mul,unassoc_mul];rfl

theorem surround_adj (A : Op (ι × κ)) : surround τ Aᴴ = (surround τ A)ᴴ := by
  change unassoc (external τ Aᴴ) = _
  rw [external_adj];rfl

theorem surround_lift (A : Op ι) :
    surround τ (liftR κ A) = liftR κ (external τ A) := by
  change unassoc ((1 : Op τ) ⊗ₖ liftR κ A) = liftR κ ((1 : Op τ) ⊗ₖ A)
  ext ⟨⟨a,i⟩,b⟩ ⟨⟨c,j⟩,k⟩
  simp [liftR,unassoc,mul_assoc]

theorem surround_unitary {U : Op (ι × κ)} (h : U ∈ unitary (Op (ι × κ))) :
    surround τ U ∈ unitary (Op ((τ × ι) × κ)) := by
  constructor
  · change (surround τ U)ᴴ * surround τ U = 1
    rw [← surround_adj,← surround_mul,show Uᴴ*U = 1 from h.1,surround_one]
  · change surround τ U * (surround τ U)ᴴ = 1
    rw [← surround_adj,← surround_mul,show U*Uᴴ = 1 from h.2,surround_one]

theorem surround_unit {A : Op (ι × κ)} (ha : IsUnit A) : IsUnit (surround τ A) :=
  IsUnit.of_mul_eq_one _ (show surround τ A * surround τ A⁻¹ = 1 by
    rw [← surround_mul,inv_r ha,surround_one])

theorem unassoc_mono {A B : Op (τ × (ι × κ))} (h : A ≤ B) : unassoc A ≤ unassoc B := by
  rw [Matrix.le_iff] at *
  exact h.submatrix _

theorem surround_norm (A : Op (ι × κ)) : ‖surround τ A‖ ≤ ‖A‖ := by
  apply norm_of_gram _ _ (norm_nonneg _)
  rw [← surround_adj,← surround_mul]
  have h := unassoc_mono (gram_bound (external τ A) _ (external_norm A))
  rw [← external_adj,← external_mul] at h
  have e (r : ℝ) : unassoc (r • (1 : Op (τ × (ι × κ)))) = r • 1 := by
    rw [← unassoc_one (τ := τ) (ι := ι) (κ := κ)];rfl
  rw [e] at h
  exact h

theorem surround_smooth {A B : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (P : Op (ι × κ)) :
    surround τ (smoothRec A B P) =
      smoothRec (external τ A) (external τ B) (surround τ P) := by
  rw [smoothRec,smoothRec,smearAt,smearAt,← (surround τ).integral_comp_comm (loop_integrable ha hb P)]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  simp only [map_smul,dressedLoop,echoZ_real,surround_mul,surround_lift,external_inv,
    external_boltz,external_echo]


end TwoD.B
