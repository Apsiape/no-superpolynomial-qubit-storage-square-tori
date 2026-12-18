import LaneB.PhysicalWeights
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

variable {σ τ υ ρ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    [Fintype υ] [DecidableEq υ] [Fintype ρ] [DecidableEq ρ]

theorem gram_compress {A : Op κ} {B : Op ι} (f : ι → κ) (hf : Function.Injective f)
    (h : (Aᴴ*A).submatrix f f = Bᴴ*B) : ‖B‖ ≤ ‖A‖ := by
  apply norm_of_gram B _ (norm_nonneg A)
  have hu := (Matrix.le_iff.mp (gram_bound A _ le_rfl)).submatrix f
  have he : (1 : Op κ).submatrix f f = 1 := by
    ext i j
    simp [Matrix.one_apply,hf.eq_iff]
  change (‖A‖^2 • (1 : Op κ).submatrix f f - (Aᴴ*A).submatrix f f).PosSemidef at hu
  rw [h,he] at hu
  exact Matrix.le_iff.mpr hu

theorem lift_back (κ : Type) [Fintype κ] [DecidableEq κ] [Nonempty κ] (X : Op ι) :
    ‖X‖ ≤ ‖liftR κ X‖ := by
  obtain ⟨k⟩ := ‹Nonempty κ›
  apply gram_compress (fun i => (i,k)) (fun _ _ ht => congrArg Prod.fst ht)
  rw [← lift_adj,← lift_mul]
  ext i j
  simp [liftR]

theorem surround_back (τ : Type) [Fintype τ] [DecidableEq τ] [Nonempty τ] (X : Op (ι × κ)) :
    ‖X‖ ≤ ‖surround τ X‖ := by
  obtain ⟨t⟩ := ‹Nonempty τ›
  let f : ι × κ → (τ × ι) × κ := fun x => ((t,x.1),x.2)
  have hf : Function.Injective f := by rintro ⟨a,b⟩ ⟨c,d⟩; simp [f]
  apply gram_compress f hf
  rw [← surround_adj,← surround_mul]
  ext ⟨a,b⟩ ⟨c,d⟩
  change (1 : Op τ) t t * (Xᴴ*X) (a,b) (c,d) = _
  rw [Matrix.one_apply_eq,one_mul]

theorem surround_inverse {D : Op (ι × κ)} (hd : IsUnit D) :
    (surround τ D)⁻¹ = surround τ D⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [← surround_mul,inv_l hd,surround_one]

theorem admissible_drop [Nonempty κ] {s : Finset S} {D : Op (τ × Config d)} {b : ℝ}
    (h : Admissible (d := d) (bothSides τ κ) (liftR κ D) s b) :
    Admissible (d := d) (external τ) D s b := by
  intro U hu hs
  apply le_trans (lift_back κ _)
  rw [similarity_apply,lift_mul,lift_mul,lift_inv]
  exact h U hu hs

theorem admissible_forget [Nonempty τ] {s : Finset S} {D : Op (Config d × κ)} {b : ℝ}
    (hd : IsUnit D) (h : Admissible (d := d) (bothSides τ κ) (surround τ D) s b) :
    Admissible (d := d) (liftC κ) D s b := by
  intro U hu hs
  apply le_trans (surround_back τ _)
  change ‖surround τ (D⁻¹ * liftR κ U * D)‖ ≤ b
  rw [surround_mul,surround_mul,← surround_inverse hd,surround_lift]
  exact h U hu hs

theorem admissible_plain [Nonempty κ] {s : Finset S} {D : Alg d} {b : ℝ}
    (h : Admissible (d := d) (liftC κ) (liftR κ D) s b) :
    Admissible (ContinuousLinearMap.id ℂ (Alg d)) D s b := by
  intro U hu hs
  apply le_trans (lift_back κ _)
  rw [similarity_apply,lift_mul,lift_mul,lift_inv]
  exact h U hu hs


end TwoD.B
