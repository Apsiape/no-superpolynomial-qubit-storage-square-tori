import Foundation.Records
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

theorem energy_hermitian (h : Interaction d) : (energy h).IsHermitian := by
  unfold Matrix.IsHermitian energy
  rw [conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => (h.herm i).eq

theorem site_hermitian (x : S) (A : Op (Local d x)) (h : A.IsHermitian) :
    (site d x A).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  rw [conjTranspose_apply]
  have he : (∀ y, y ≠ x → j y = i y) ↔ (∀ y, y ≠ x → i y = j y) :=
    ⟨fun a y hy => (a y hy).symm, fun a y hy => (a y hy).symm⟩
  simp only [site, of_apply, he, apply_ite star, star_zero, h.apply]

theorem hsSq_nonneg (X : Op ι) : 0 ≤ hsSq X :=
  (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self X).trace_nonneg).1

theorem grad_nonneg (F : Tests d) (W X : Alg d) : 0 ≤ grad F W X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hsSq_nonneg _

theorem jointGrad_nonneg (F : Tests d) (W : Alg d) (X : Op (Config d × Bit)) :
    0 ≤ jointGrad F W X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hsSq_nonneg _

theorem boltz_zero (β : ℝ) : boltz β (0 : Op ι) = 1 := by
  simp [boltz, NormedSpace.exp_zero]

theorem partition_zero (β : ℝ) : partition β (0 : Op ι) = Fintype.card ι := by
  simp [partition, boltz_zero]

theorem gibbs_zero (β : ℝ) :
    gibbs β (0 : Op ι) = (Fintype.card ι : ℝ)⁻¹ • (1 : Op ι) := by
  rw [gibbs, boltz_zero, partition_zero]

theorem G_zero (β : ℝ) :
    G β (0 : Op ι) = (Real.sqrt (Fintype.card ι))⁻¹ • (1 : Op ι) := by
  rw [G, boltz_zero, partition_zero]

theorem kms_zero (β : ℝ) (X Y : Op ι) :
    kms (G β 0) X Y = (Fintype.card ι : ℝ)⁻¹ • trace (Xᴴ*Y) := by
  rw [kms, G_zero, smul_mul_assoc, one_mul, smul_mul_assoc,
    mul_smul_comm, mul_one, smul_smul, ← mul_inv,
    Real.mul_self_sqrt (by positivity), smul_mul_assoc, trace_smul]

theorem kms_zero_nonneg (β : ℝ) (X : Op ι) :
    0 ≤ (kms (G β 0) X X).re := by
  rw [kms_zero, Complex.real_smul, Complex.re_ofReal_mul]
  exact mul_nonneg (by positivity) (hsSq_nonneg X)

theorem line_average_const (a : ℝ) (ha : 0 < a) (X : Op ι) :
    average (.linewidth a ha) (fun _ => X) = X := by
  simp only [average, integral_const, Measure.real, Measure.restrict_apply_univ,
    Real.volume_Icc, smul_smul]
  norm_num

theorem jumpSum_zero (a β : ℝ) (ha : 0 < a) (l : Letters d) (P : Alg d → Alg d) :
    jumpSum (.linewidth a ha) β 0 l P = ∑ x, ∑ j, P (site d x (l.A x j)) := by
  simp [jumpSum, adCalc, multiplier, line_average_const]

theorem ref_zero (a β : ℝ) (ha : 0 < a) (l : Letters d) (X : Alg d) :
    refGen (.linewidth a ha) β 0 l X =
      ∑ x, ∑ j, dissipator (site d x (l.A x j)) X := by
  simp [refGen, jumpSum_zero, adCalc, bracket]

theorem bracket_pair (J X Y : Op ι) (hJ : J.IsHermitian) :
    trace (Xᴴ * bracket J Y) = trace ((bracket J X)ᴴ * Y) := by
  simp only [bracket, conjTranspose_sub, conjTranspose_mul, hJ.eq, sub_mul,
    mul_sub, trace_sub, ← mul_assoc]
  rw [trace_mul_cycle Xᴴ Y J]

theorem double_bracket (J X : Op ι) (hJ : J.IsHermitian) :
    dissipator J X = (-(2:ℂ)⁻¹) • bracket J (bracket J X) := by
  simp only [dissipator, hJ.eq, bracket, mul_sub, sub_mul, mul_assoc]
  have h' : J * (X * J) = ((2:ℂ)⁻¹+(2:ℂ)⁻¹) • (J * (X*J)) := by norm_num
  conv_lhs => lhs; rw [h']
  simp only [neg_smul, smul_add, smul_sub, add_smul]
  abel

theorem diss_pair (J X Y : Op ι) (hJ : J.IsHermitian) :
    trace (Xᴴ * dissipator J Y) = (-(2:ℂ)⁻¹) * trace ((bracket J X)ᴴ * bracket J Y) := by
  rw [double_bracket J Y hJ, mul_smul_comm, trace_smul, bracket_pair J X _ hJ]
  rfl

theorem kms_diss (β : ℝ) (J X Y : Op ι) (hJ : J.IsHermitian) :
    kms (G β 0) X (dissipator J Y) =
    (-(2:ℂ)⁻¹) * kms (G β 0) (bracket J X) (bracket J Y) := by
  rw [kms_zero, kms_zero, diss_pair J X Y hJ, mul_smul_comm]

theorem kms_ref_zero (a β : ℝ) (ha : 0 < a) (l : Letters d) (X Y : Alg d) :
    kms (G β 0) X (refGen (.linewidth a ha) β 0 l Y) =
    ∑ x, ∑ j, (-(2:ℂ)⁻¹) * kms (G β 0)
      (bracket (site d x (l.A x j)) X) (bracket (site d x (l.A x j)) Y) := by
  rw [ref_zero, kms]
  simp only [Matrix.mul_sum, trace_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ =>
    kms_diss β _ X Y (site_hermitian x _ (l.herm x j))

theorem line_form (a β : ℝ) (ha : 0 < a) (l : Letters d) (X : Alg d) :
    D (.linewidth a ha) β 0 l X =
    (1/2:ℝ) * ∑ x, ∑ j, (kmsNorm (G β 0) (bracket (site d x (l.A x j)) X))^2 := by
  rw [D, kms_ref_zero]
  simp only [Complex.re_sum, ← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
  rw [kmsNorm, Real.sq_sqrt (kms_zero_nonneg _ _)]
  rw [show (-(2:ℂ)⁻¹) = ((-(2:ℝ)⁻¹ : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  ring

theorem line_nontrivial : Nontriviality_statement := by
  intro S _ _ e F β a _ ha X
  exact line_form a β ha (orthList F) X

theorem kms_conj_zero (β : ℝ) (X Y : Op ι) :
    star (kms (G β 0) X Y) = kms (G β 0) Y X := by
  rw [kms_zero, kms_zero, star_smul, star_trivial, ← trace_conjTranspose,
    conjTranspose_mul, conjTranspose_conjTranspose]

theorem line_symmetric (a β : ℝ) (ha : 0 < a) (l : Letters d) :
    SymmetricKMS (G β 0) (refGen (.linewidth a ha) β 0 l) := by
  intro X Y
  rw [← kms_conj_zero β Y, kms_ref_zero, kms_ref_zero]
  simp only [star_sum, star_mul', star_neg, star_inv₀, star_ofNat, kms_conj_zero]

theorem line_markov (a β : ℝ) (ha : 0 < a) (l : Letters d) :
    Markov (refGen (.linewidth a ha) β 0 l) := by
  let J := (x : S) × Fin (l.count x)
  let e := (Fintype.equivFin J).symm
  let B : J → Alg d := fun p => site d p.1 (l.A p.1 p.2)
  refine ⟨0, isHermitian_zero, Fintype.card J, B ∘ e, ?_⟩
  intro X
  rw [ref_zero]
  simp only [bracket, zero_mul, mul_zero, sub_zero, smul_zero, zero_add, Function.comp_apply]
  exact ((e.sum_comp (fun p => dissipator (B p) X)).trans
    (Fintype.sum_sigma (fun p => dissipator (B p) X))).symm

theorem line_floor (a β : ℝ) (ha : 0 < a) (l : Letters d) :
    FloorAt (lineFloor a ha) β 0 l (refGen (.linewidth a ha) β 0 l) := by
  refine ⟨⟨0, _, line_markov a β ha l, line_symmetric a β ha l, ?_⟩, ?_⟩
  · intro X
    rw [zero_smul, zero_add]
  · intro X
    simp [lineFloor, D]

end TwoD

