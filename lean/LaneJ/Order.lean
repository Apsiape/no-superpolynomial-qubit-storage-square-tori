import Foundation
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

theorem psd_iff {A B : Op ι} : lePSD A B ↔ A ≤ B := by
  rw [Matrix.le_iff]
  rfl

theorem gram_bound (X : Op ι) (t : ℝ) (h : ‖X‖ ≤ t) :
    Xᴴ * X ≤ t^2 • (1 : Op ι) := by
  have e := CStarAlgebra.norm_le_iff_le_algebraMap (Xᴴ * X) (sq_nonneg t)
    (posSemidef_conjTranspose_mul_self X).nonneg
  rw [Matrix.l2_opNorm_conjTranspose_mul_self, ← pow_two, Algebra.algebraMap_eq_smul_one] at e
  exact e.mp (pow_le_pow_left₀ (norm_nonneg _) h 2)

theorem norm_of_gram (X : Op ι) (t : ℝ) (ht : 0 ≤ t)
    (h : Xᴴ * X ≤ t^2 • (1 : Op ι)) : ‖X‖ ≤ t := by
  have e := CStarAlgebra.norm_le_iff_le_algebraMap (Xᴴ * X) (sq_nonneg t)
    (posSemidef_conjTranspose_mul_self X).nonneg
  rw [Matrix.l2_opNorm_conjTranspose_mul_self, ← pow_two, Algebra.algebraMap_eq_smul_one] at e
  exact le_of_sq_le_sq (e.mpr h) ht

theorem amp_mono (V : Matrix κ ι ℂ) {A B : Op ι} (h : A ≤ B) :
    V * A * Vᴴ ≤ V * B * Vᴴ := by
  rw [Matrix.le_iff] at *
  simpa only [Matrix.mul_sub, Matrix.sub_mul] using h.mul_mul_conjTranspose_same V

theorem gram_lower (D : Op ι) (t : ℝ) (hd : ‖D‖ ≤ t) (ht : t < 1) :
    (1-t)^2 • (1 : Op ι) ≤ (1+D) * (1+D)ᴴ := by
  rcases ((norm_nonneg _).trans hd).eq_or_lt with e|e
  · subst t
    rw [norm_le_zero_iff.mp hd]
    simp
  have hh := gram_bound Dᴴ t (by rwa [Matrix.l2_opNorm_conjTranspose])
  rw [conjTranspose_conjTranspose, Matrix.le_iff] at hh
  have hp := (posSemidef_self_mul_conjTranspose (D + t • (1 : Op ι))).add
    (hh.smul (sub_nonneg.mpr ht.le))
  rw [Matrix.le_iff]
  have he : (D + t • (1 : Op ι)) * (D + t • (1 : Op ι))ᴴ +
      (1-t) • (t^2 • (1 : Op ι) - D * Dᴴ) =
      t • ((1+D)*(1+D)ᴴ - (1-t)^2 • (1 : Op ι)) := by
    simp only [conjTranspose_add, conjTranspose_smul, star_trivial, conjTranspose_one,
      add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  rw [he] at hp
  simpa [smul_smul, e.ne'] using hp.smul (inv_pos.mpr e).le

theorem relative_order (A B : Op ι) (t : ℝ) (h : IsUnit B)
    (hc : ‖rel B A - 1‖ ≤ t) (ht : t < 1) :
    lePSD ((1-t)^2 • (B*Bᴴ)) (A*Aᴴ) ∧ lePSD (A*Aᴴ) ((1+t)^2 • (B*Bᴴ)) := by
  have hlo := gram_lower _ _ hc ht
  rw [add_sub_cancel] at hlo
  have hu : ‖(rel B A)ᴴ‖ ≤ 1+t := by
    rw [Matrix.l2_opNorm_conjTranspose]
    have h1 : ‖(1:Op ι)‖ ≤ 1 := by
      simpa using product_norm (ι := ι) (m := 0) (fun _ => 1) (by intro i; exact Fin.elim0 i)
    calc
      _ = ‖1 + (rel B A - 1)‖ := by rw [add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 hc)
  have hhi := gram_bound _ _ hu
  rw [conjTranspose_conjTranspose] at hhi
  have e : B * rel B A = A := by
    rw [rel, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv B (B.isUnit_iff_isUnit_det.mp h), one_mul]
  have f : B * (rel B A * (rel B A)ᴴ) * Bᴴ = A * Aᴴ := by
    rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, ← conjTranspose_mul, e]
  rw [psd_iff, psd_iff]
  constructor
  · simpa only [f, mul_smul_comm, smul_mul_assoc, mul_one] using amp_mono B hlo
  · simpa only [f, mul_smul_comm, smul_mul_assoc, mul_one] using amp_mono B hhi

theorem mass_mono {A B : Op ι} (h : A ≤ B) : mass A ≤ mass B := by
  rw [Matrix.le_iff] at h
  have ht := (Complex.nonneg_iff.mp h.trace_nonneg).1
  simpa [mass, trace_sub] using ht

theorem mass_amp (X : Op ι) : mass (X*Xᴴ) = hsSq X := by
  rw [mass, trace_mul_comm]
  rfl

theorem right_mono {V W : Op ι} (h : V * Vᴴ ≤ W * Wᴴ) (X : Op ι) :
    rightNorm V X ≤ rightNorm W X := by
  apply Real.sqrt_le_sqrt
  rw [← mass_amp, ← mass_amp, conjTranspose_mul, conjTranspose_mul]
  simpa only [Matrix.mul_assoc] using mass_mono (amp_mono X h)

theorem mass_smul (r : ℝ) (A : Op ι) : mass (r • A) = r * mass A := by
  simp [mass, trace_smul, Complex.real_smul]

theorem normalize_order {A B : Op ι} {a b : ℝ} (ha : 0 < mass A) (hb : 0 < mass B)
    (la : a • B ≤ A) (ua : A ≤ b • B) (p : 0 < a) (he : 0 ≤ B) :
    (a/b) • ((mass B)⁻¹ • B) ≤ (mass A)⁻¹ • A ∧
    (mass A)⁻¹ • A ≤ (b/a) • ((mass B)⁻¹ • B) := by
  have h1 := mass_mono la
  have h2 := mass_mono ua
  rw [mass_smul] at h1 h2
  have q : 0 < b := pos_of_mul_pos_left (ha.trans_le h2) hb.le
  constructor
  · refine le_trans ?_ (smul_le_smul_of_nonneg_left la (inv_pos.mpr ha).le)
    rw [smul_smul,smul_smul]
    apply smul_le_smul_of_nonneg_right _ he
    field_simp
    nlinarith
  · refine le_trans (smul_le_smul_of_nonneg_left ua (inv_pos.mpr ha).le) ?_
    rw [smul_smul,smul_smul]
    apply smul_le_smul_of_nonneg_right _ he
    field_simp
    nlinarith

end TwoD.J
