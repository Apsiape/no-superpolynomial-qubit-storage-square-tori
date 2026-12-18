import LaneB.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

theorem co_gram_bound (X : Op ι) (c : ℝ) (hx : ‖X‖ ≤ c) :
    X * Xᴴ ≤ c^2 • (1 : Op ι) := by
  simpa only [conjTranspose_conjTranspose] using gram_bound Xᴴ c
    (by rwa [Matrix.l2_opNorm_conjTranspose])

theorem norm_of_co_gram (X : Op ι) (c : ℝ) (hc : 0 ≤ c)
    (h : X * Xᴴ ≤ c^2 • (1 : Op ι)) : ‖X‖ ≤ c := by
  rw [← Matrix.l2_opNorm_conjTranspose]
  exact norm_of_gram _ _ hc (by rwa [conjTranspose_conjTranspose])

theorem relative_norm {A B : Op ι} {c : ℝ} (hb : IsUnit B) (hc : 0 ≤ c)
    (h : A * Aᴴ ≤ c^2 • (B*Bᴴ)) : ‖B⁻¹*A‖ ≤ c := by
  have he := amp_mono B⁻¹ h
  have hi := Matrix.nonsing_inv_mul B (B.isUnit_iff_isUnit_det.mp hb)
  apply norm_of_co_gram _ _ hc
  rw [mul_smul_comm,smul_mul_assoc,← mul_assoc B⁻¹ B,hi,one_mul,
    ← conjTranspose_mul,hi,conjTranspose_one] at he
  simpa only [conjTranspose_mul,mul_assoc] using he

theorem sqrt_gram (D : Op ι) (hd : 0 ≤ D) : CFC.sqrt D * (CFC.sqrt D)ᴴ = D := by
  have h : IsSelfAdjoint (CFC.sqrt D) := (CFC.sqrt_nonneg D).isSelfAdjoint
  rw [← Matrix.star_eq_conjTranspose,h,CFC.sqrt_mul_sqrt_self D hd]

theorem bands_entry (A D : Op ι) (c : ℝ) (hd : D.PosDef) (hc : 0 ≤ c)
    (h : lePSD (A*D*Aᴴ) (c^2 • D)) : ‖(CFC.sqrt D)⁻¹ * A * CFC.sqrt D‖ ≤ c := by
  have hn := hd.posSemidef.nonneg
  have hi := (CFC.isUnit_sqrt_iff D hn).mpr hd.isUnit
  rw [mul_assoc]
  apply relative_norm hi hc
  rw [conjTranspose_mul,mul_assoc,← mul_assoc (CFC.sqrt D),sqrt_gram D hn,← mul_assoc]
  exact psd_iff.mp h

end TwoD.B
