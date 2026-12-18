import Foundation.Finite
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

def halfRoot : ℂ := (Real.sqrt (1/2) : ℝ)
theorem halfRoot_star : star halfRoot = halfRoot := by simp [halfRoot]
theorem halfRoot_sq : halfRoot^2 = 1/2 := by
  unfold halfRoot
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

def coeff {n : ℕ} (i j : Fin n) : ℂ :=
  if i = j then 1 else if i < j then halfRoot else halfRoot * Complex.I

def coeff' {n : ℕ} (i j : Fin n) : ℂ :=
  if i = j then 0 else star (coeff i j)

def standardTest {n : ℕ} (p : Fin n × Fin n) : Op (Fin n) :=
  Matrix.single p.1 p.2 (coeff p.1 p.2) + Matrix.single p.2 p.1 (coeff' p.1 p.2)

theorem standard_hermitian {n : ℕ} (p : Fin n × Fin n) :
    (standardTest p).IsHermitian := by
  rcases p with ⟨i,j⟩
  by_cases h : i = j
  · subst j
    simp [IsHermitian, standardTest, coeff, coeff', conjTranspose_single]
  · simp [IsHermitian, standardTest, coeff', h, conjTranspose_single, add_comm]

theorem coeff_norm {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    coeff i j * coeff' i j + coeff' i j * coeff i j = 1 := by
  rw [coeff', ite_eq_right h, coeff, ite_eq_right h]
  have hh := halfRoot_sq
  have hi := Complex.I_sq
  split
  · rw [halfRoot_star]
    linear_combination 2 * hh
  · simp only [star_mul', halfRoot_star, Complex.star_def, Complex.conj_I]
    linear_combination -2 * Complex.I^2 * hh - hi

theorem coeff_reverse {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    coeff i j * coeff j i + coeff' i j * coeff' j i = 0 := by
  rcases lt_or_gt_of_ne h with hlt|hlt
  · simp [coeff', coeff, h, h.symm, hlt, not_lt.mpr hlt.le, halfRoot_star]
  · simp [coeff', coeff, h, h.symm, hlt, not_lt.mpr hlt.le, halfRoot_star]

theorem standard_orthogonal {n : ℕ} (p q : Fin n × Fin n) :
    trace (standardTest p * standardTest q) = if p = q then 1 else 0 := by
  rcases p with ⟨i,j⟩
  rcases q with ⟨k,l⟩
  simp only [standardTest, add_mul, trace_add, trace_single_mul,
    Matrix.add_apply, Matrix.single_apply, smul_eq_mul, Prod.mk.injEq]
  by_cases h : i = k ∧ j = l
  · obtain ⟨rfl,rfl⟩ := h
    by_cases he : i = j
    · subst j; simp [coeff, coeff']
    · simpa [he, Ne.symm he] using coeff_norm he
  · by_cases g : i = l ∧ j = k
    · obtain ⟨rfl,rfl⟩ := g
      have he : i ≠ j := fun hij => h ⟨hij,hij.symm⟩
      simpa [he, he.symm] using coeff_reverse he
    · have h' : ¬(k = i ∧ l = j) := fun he => h ⟨he.1.symm,he.2.symm⟩
      have g' : ¬(k = j ∧ l = i) := fun he => g ⟨he.2.symm,he.1.symm⟩
      simp [h,h',g', show ¬(l = i ∧ k = j) from fun he => g' he.symm,
        show ¬(l = j ∧ k = i) from fun he => h' he.symm]

def testIndex (d : Sites S) (x : S) : Labels d x ≃ Local d x × Local d x :=
  Fintype.equivOfCardEq (by simp [Labels, Local, pow_two])

def standardTests (d : Sites S) : Tests d where
  F x i := standardTest (testIndex d x i)
  herm _ _ := standard_hermitian _
  ortho x i j := by rw [standard_orthogonal]; simp

theorem tests_exist (d : Sites S) : Nonempty (Tests d) := ⟨standardTests d⟩

theorem trace_parseval (F : Tests d) (x : S) (Z : Op (Local d x)) :
    hsSq Z = ∑ i, ‖trace (F.F x i * Z)‖^2 := by
  let c := fun i => trace (F.F x i * Z)
  have he : Zᴴ = ∑ i, star (c i) • F.F x i := by
    calc
      _ = (∑ i, c i • F.F x i)ᴴ := congrArg _ (tests_expand F x Z).symm
      _ = _ := by simp only [conjTranspose_sum, conjTranspose_smul, (F.herm x _).eq]
  rw [hsSq, he, Matrix.sum_mul, trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_mul_assoc, trace_smul, smul_eq_mul]
  change (star (c i) * c i).re = ‖c i‖^2
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

theorem orth_frame (F : Tests d) : Frame 1 (orthList F) := by
  intro x Z hz _
  rw [one_mul]
  have ht := trace_parseval F x Z
  rw [hsSq, hz.eq] at ht
  exact ht.le

end TwoD
