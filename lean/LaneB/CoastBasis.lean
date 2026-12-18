import LaneB.CoastPlan
import LaneB.TraceCondition
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
set_option linter.unusedSectionVars false
open TwoD.J
variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

theorem basis_back_symm (q : ι ≃ κ) (X : Op κ) : inBasis q.symm (inBasis q X) = X :=
  inBasis_back q.symm X

theorem basis_inj (q : ι ≃ κ) : Function.Injective (inBasis q) := by
  intro X Y h
  simpa only [basis_back_symm] using congrArg (inBasis q.symm) h

theorem basis_unit (q : ι ≃ κ) {X : Op κ} (h : IsUnit X) : IsUnit (inBasis q X) :=
  IsUnit.of_mul_eq_one (inBasis q X⁻¹) (by rw [← inBasis_mul,inv_r h,inBasis_one])

theorem basis_norm (q : ι ≃ κ) (X : Op κ) : ‖inBasis q X‖ = ‖X‖ := by
  apply le_antisymm (permuted_norm _ _)
  have h : ‖inBasis q.symm (inBasis q X)‖ ≤ ‖inBasis q X‖ := permuted_norm _ _
  rw [basis_back_symm] at h
  exact h

theorem basis_comm (q : ι ≃ κ) {X Y : Op κ} :
    Commute (inBasis q X) (inBasis q Y) ↔ Commute X Y := by
  change _ * _ = _ * _ ↔ _ * _ = _ * _
  rw [← inBasis_mul,← inBasis_mul,(basis_inj q).eq_iff]

theorem basis_reflect (q : ι ≃ κ) {X : Op κ} {A : Op ι} :
    inBasis q X = A ↔ X = inBasis q.symm A := by
  constructor
  · rintro rfl; exact (basis_back_symm q _).symm
  · rintro rfl; exact inBasis_back q _

theorem basis_inv (q : ι ≃ κ) {X : Op κ} (h : IsUnit X) :
    inBasis q X⁻¹ = (inBasis q X)⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  rw [← inBasis_mul,inv_l h,inBasis_one]

theorem basis_sim (q : ι ≃ κ) {D : Op κ} (h : IsUnit D) (X : Op κ) :
    inBasis q (similarity D X) = similarity (inBasis q D) (inBasis q X) := by
  rw [similarity_apply,similarity_apply,inBasis_mul,inBasis_mul,basis_inv _ h]

def lay (q : τ ≃ (ι × κ)) (X : Op ι) := inBasis q (liftR κ X)

variable (q : τ ≃ (ι × κ))

theorem lay_mul (X Y : Op ι) : lay q (X*Y) = lay q X * lay q Y := by
  rw [lay,lift_mul,inBasis_mul]; rfl

theorem lay_one : lay q 1 = 1 := by rw [lay,lift_one,inBasis_one]

theorem lay_adj (X : Op ι) : lay q Xᴴ = (lay q X)ᴴ := by rw [lay,lift_adj,inBasis_adj]; rfl

theorem lay_add (X Y : Op ι) : lay q (X+Y) = lay q X + lay q Y := by
  have he : liftR κ (X+Y) = liftR κ X + liftR κ Y := map_add (liftC κ) _ _
  rw [lay,he]; rfl

theorem lay_norm [Nonempty κ] (X : Op ι) : ‖lay q X‖ = ‖X‖ := by
  rw [lay,basis_norm]
  exact le_antisymm (lift_norm _) (lift_back _ _)

theorem lay_inj [Nonempty κ] : Function.Injective (lay q) := by
  intro X Y h
  have he : lay q (X-Y) = 0 := by
    rw [lay,lift_sub,show inBasis q (liftR κ X-liftR κ Y) = lay q X-lay q Y from rfl,h,sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp (by rw [← lay_norm q,he,norm_zero]))

theorem lay_comm [Nonempty κ] {X Y : Op ι} : Commute (lay q X) (lay q Y) ↔ Commute X Y := by
  change _ * _ = _ * _ ↔ _ * _ = _ * _
  rw [← lay_mul,← lay_mul,(lay_inj q).eq_iff]

theorem lay_herm [Nonempty κ] {X : Op ι} (hx : (lay q X).IsHermitian) : X.IsHermitian :=
  lay_inj q (by rw [lay_adj,hx.eq])

theorem lay_unitary [Nonempty κ] {X : Op ι} (hx : lay q X ∈ unitary (Op τ)) :
    X ∈ unitary (Op ι) :=
  ⟨lay_inj q (by rw [lay_mul,lay_one,Matrix.star_eq_conjTranspose,lay_adj]; exact hx.1),
   lay_inj q (by rw [lay_mul,lay_one,Matrix.star_eq_conjTranspose,lay_adj]; exact hx.2)⟩

theorem lay_boltz (X : Op ι) (t : ℝ) : lay q (boltz t X) = boltz t (lay q X) := by
  rw [lay,lift_boltz,boltz,boltz,inBasis,along_exp]
  rfl

theorem lay_wave (X : Op ι) (t : ℝ) : lay q (wave X t) = wave (lay q X) t := by
  rw [lay,lift_wave,wave,wave,inBasis,along_exp]
  rfl

theorem lay_echo (X Y : Op ι) (t : ℝ) :
    lay q (echo X Y t) = echo (lay q X) (lay q Y) t := by
  rw [echo,lay_mul,lay_wave,lay_wave,echo]

end TwoD.B

