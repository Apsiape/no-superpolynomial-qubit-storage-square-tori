import LaneB.Kadison
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

theorem hc_pos {X : Op ι} (hx : HC X) : 0 ≤ 1 - X := by
  have h := IsSelfAdjoint.le_algebraMap_norm_self X hx.1
  rw [Algebra.algebraMap_eq_smul_one] at h
  apply sub_nonneg.mpr
  exact h.trans (by simpa using smul_le_smul_of_nonneg_right hx.2 (zero_le_one : (0 : Op ι) ≤ 1))

theorem hc_neg {X : Op ι} (hx : HC X) : HC (-X) :=
  ⟨hx.1.neg, by rw [norm_neg]; exact hx.2⟩

theorem mass_mul_mono {A B X : Op ι} (h : A ≤ B) (hx : 0 ≤ X) :
    mass (A * X) ≤ mass (B * X) := by
  obtain ⟨Y,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
  have e (Z : Op ι) : mass (Z * (star Y * Y)) = mass (Y * Z * Yᴴ) := by
    rw [mass, mass, ← Matrix.mul_assoc, trace_mul_comm _ Y, ← Matrix.mul_assoc]; rfl
  rw [e,e]
  exact mass_mono (amp_mono _ h)

theorem mass_mul_abs {A X : Op ι} (h : 0 ≤ A) (hx : HC X) :
    |mass (A * X)| ≤ mass A := by
  have e (Y : Op ι) (hy : HC Y) : mass (A * Y) ≤ mass A := by
    have hp := mass_mul_mono h (hc_pos hy)
    simpa [mass, mul_sub, trace_sub] using hp
  exact abs_le.mpr ⟨by simpa [mass, neg_le] using e (-X) (hc_neg hx), e X hx⟩

theorem close_test {A B X : Op ι} {ε : ℝ} (h : Close ε A B) (hx : HC X) :
    |mass ((A-B) * X)| ≤ ε * mass B := by
  have e (Y : Op ι) (hy : HC Y) : mass ((A-B) * Y) ≤ ε * mass B := by
    have h1 := mass_mul_mono (psd_iff.mp h.1) (hc_pos hy)
    have h2 := mass_mul_mono (psd_iff.mp h.2) (hc_pos (hc_neg hy))
    simp only [sub_neg_eq_add, smul_mul_assoc, mul_sub, mul_add, mul_one] at h1 h2
    simp only [mass, trace_add, trace_sub,trace_smul,Complex.real_smul,Complex.re_ofReal_mul, Complex.add_re, Complex.sub_re, sub_mul] at *
    linarith
  exact abs_le.mpr ⟨by simpa [mass, neg_le] using e (-X) (hc_neg hx), e X hx⟩

theorem rotate_mass (U : Matrix.unitaryGroup ι ℂ) (X : Op ι) : mass (rotate U X) = mass X := by
  rw [mass, rotate, Unitary.conjStarAlgAut_star_apply, trace_mul_comm _ (U : Op ι),
    ← Matrix.mul_assoc, show (U : Op ι) * star (U : Op ι) = 1 from U.property.2, one_mul]
  rfl

theorem rotate_norm (U : Matrix.unitaryGroup ι ℂ) (X : Op ι) : ‖rotate U X‖ = ‖X‖ := by
  rw [rotate, Unitary.conjStarAlgAut_star_apply, CStarRing.norm_mul_coe_unitary]
  exact CStarRing.norm_coe_unitary_mul (star U) X

def hermTraceNorm {A : Op ι} (h : A.IsHermitian) : ℝ := ∑ i, |h.eigenvalues i|

theorem hermTrace_le {A : Op ι} (h : A.IsHermitian) {X : Op ι} (hx : ‖X‖ ≤ 1) :
    |mass (A*X)| ≤ hermTraceNorm h := by
  let U := h.eigenvectorUnitary
  rw [← rotate_mass U, map_mul, rotate_diag h]
  simp only [mass, trace, Complex.re_sum, diag_apply, realDiag, diagonal_mul, Complex.re_ofReal_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  have ht := (Complex.abs_re_le_norm (rotate U X i i)).trans (entry_le (rotate U X) i i)
  rw [rotate_norm] at ht
  exact mul_le_of_le_one_right (abs_nonneg _) (ht.trans hx)

theorem hermTrace_witness {A : Op ι} (h : A.IsHermitian) :
    ∃ X, HC X ∧ mass (A*X) = hermTraceNorm h := by
  let U := h.eigenvectorUnitary
  let s : ι → ℝ := fun i => if h.eigenvalues i < 0 then -1 else 1
  let X := (rotate U).symm (realDiag s)
  have e : rotate U X = realDiag s := (rotate U).apply_symm_apply _
  refine ⟨X, ⟨?_,?_⟩,?_⟩
  · change star X = X
    apply (rotate U).injective
    change rotate U (star X) = rotate U X
    rw [map_star,e]
    simp [realDiag, Matrix.star_eq_conjTranspose]
  · rw [← rotate_norm U X,e,realDiag,Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    dsimp [s]
    split <;> simp
  · rw [← rotate_mass U, map_mul, rotate_diag h, e]
    simp only [mass, trace, Complex.re_sum, diag_apply, realDiag, diagonal_mul,
      Complex.re_ofReal_mul, diagonal_apply_eq, Complex.ofReal_re, hermTraceNorm]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [s]
    split
    · rw [mul_neg_one, abs_of_neg ‹_›]
    · rw [mul_one, abs_of_nonneg (le_of_not_gt ‹_›)]

theorem close_trace {A B : Op ι} {ε : ℝ} (h : Close ε A B) (hd : (A-B).IsHermitian) :
    hermTraceNorm hd ≤ ε * mass B := by
  obtain ⟨X,hx,e⟩ := hermTrace_witness hd
  rw [← e]
  exact (le_abs_self _).trans (close_test h hx)

theorem hermTrace_contract {τ : Type} [Fintype τ] (V : τ → Matrix κ ι ℂ)
    (hv : pull V 1 ≤ 1) {A : Op ι} (ha : A.IsHermitian) :
    hermTraceNorm (push_herm V ha) ≤ hermTraceNorm ha := by
  obtain ⟨X,hx,e⟩ := hermTrace_witness (push_herm V ha)
  rw [← e,mass,pull_dual]
  exact (le_abs_self _).trans (hermTrace_le ha (pull_HC V hv hx).2)

end TwoD.B
