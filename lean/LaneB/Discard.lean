import LaneB.Register
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {τ : Type} [Fintype τ]

def discardCols (C : Op (ι × κ)) (p : κ × κ) :=
  colFamily C p.1 * (basisInsert ι p.2)ᴴ

theorem discard_pull (C X : Op (ι × κ)) :
    pull (discardCols C) X = liftR κ (trOut (Cᴴ*X*C)) := by
  rw [column_pull,← lifted_push]
  simp only [discardCols,pull,pushState,Fintype.sum_prod_type,conjTranspose_mul,
    conjTranspose_conjTranspose,Matrix.sum_mul,Matrix.mul_sum,Matrix.mul_assoc]
  rw [Finset.sum_comm]

theorem discard_push (C X : Op (ι × κ)) :
    pushState (discardCols C) X = amp C (liftR κ (trOut X)) := by
  have ht : trOut X = pull (basisInsert ι) X := by
    have h := column_pull (1 : Op (ι × κ)) X
    have e : colFamily (1 : Op (ι × κ)) = basisInsert ι := by
      funext a
      rw [← insert_columns,Matrix.one_mul]
    simpa only [conjTranspose_one,one_mul,mul_one,e] using h
  rw [ht,← column_push]
  simp only [discardCols,pushState,pull,Fintype.sum_prod_type,conjTranspose_mul,
    conjTranspose_conjTranspose,Matrix.sum_mul,Matrix.mul_sum,Matrix.mul_assoc]

def scaledFamily (a : ℝ) (V : τ → Matrix κ ι ℂ) := fun i => Real.sqrt a • V i

theorem scaled_pull {a : ℝ} (ha : 0 ≤ a) (V : τ → Matrix κ ι ℂ) (X : Op κ) :
    pull (scaledFamily a V) X = a • pull V X := by
  simp only [scaledFamily,pull,Finset.smul_sum,conjTranspose_smul,star_trivial,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,Real.mul_self_sqrt ha]

theorem scaled_push {a : ℝ} (ha : 0 ≤ a) (V : τ → Matrix κ ι ℂ) (X : Op ι) :
    pushState (scaledFamily a V) X = a • pushState V X := by
  simp only [scaledFamily,pushState,Finset.smul_sum,conjTranspose_smul,star_trivial,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,Real.mul_self_sqrt ha]

theorem normal_family {a : ℝ} (ha : 0 ≤ a) {V : τ → Matrix κ ι ℂ}
    (ht : Close a (pull V 1) 1) :
    let R := scaledFamily (1+a)⁻¹ V
    pull R 1 ≤ 1 ∧ ‖1-pull R 1‖ ≤ 2*a := by
  dsimp only
  have hp : 0 < 1+a := by positivity
  rw [scaled_pull (by positivity)]
  have hu : (1+a)⁻¹ • pull V 1 ≤ 1 := by
    have h := smul_le_smul_of_nonneg_left (psd_iff.mp ht.2) (inv_pos.mpr hp).le
    simpa only [smul_smul,inv_mul_cancel₀ hp.ne',one_smul] using h
  refine ⟨hu,?_⟩
  apply (CStarAlgebra.norm_le_iff_le_algebraMap _ (by positivity) (sub_nonneg.mpr hu)).mpr
  rw [Algebra.algebraMap_eq_smul_one,sub_le_comm,← one_smul ℝ (1 : Op ι),
    ← smul_assoc,smul_eq_mul,mul_one,← sub_smul]
  have h := smul_le_smul_of_nonneg_left (psd_iff.mp ht.1) (inv_pos.mpr hp).le
  rw [smul_smul] at h
  apply le_trans _ h
  apply smul_le_smul_of_nonneg_right _ zero_le_one
  rw [← div_eq_inv_mul,le_div_iff₀ hp]
  nlinarith

def reduced (a : ℝ) (C : Op (ι × κ)) :=
  scaledFamily (1+a)⁻¹ (discardCols C)

theorem reduced_one {a : ℝ} (ha : 0 ≤ a) {C : Op (ι × κ)}
    (ht : Close a (trOut (Cᴴ*C)) 1) :
    pull (reduced a C) 1 ≤ 1 ∧ ‖1-pull (reduced a C) 1‖ ≤ 2*a := by
  apply normal_family ha
  rw [discard_pull,mul_one]
  simpa only [lift_one] using (close_lift (κ := κ) ht)

theorem reduced_range {a : ℝ} (ha : 0 ≤ a) (C X : Op (ι × κ)) :
    ∃ Y : Op ι, pull (reduced a C) X = liftR κ Y := by
  refine ⟨(1+a)⁻¹ • trOut (Cᴴ * X * C),?_⟩
  rw [reduced,scaled_pull (by positivity),discard_pull]
  exact (map_smul ((liftC κ).restrictScalars ℝ) _ _).symm


end TwoD.B
