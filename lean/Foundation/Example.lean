import Foundation.Evolution
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

def fourLetters : Fin 4 → Op Bit :=
  ![!![1,0;0,0], !![0,0;0,1], !![0,1;1,0], !![0,-Complex.I;Complex.I,0]]

theorem four_herm (i : Fin 4) : (fourLetters i).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [fourLetters]

theorem four_frame (Z : Op Bit) :
    (trace (Z * Z)).re ≤ ∑ j, ‖trace (fourLetters j * Z)‖^2 := by
  simp only [Fin.sum_univ_succ, fourLetters, Matrix.trace_fin_two, Matrix.mul_apply]
  norm_num [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  nlinarith [sq_nonneg ((Z 0 1).re - (Z 1 0).re),
    sq_nonneg ((Z 0 1).im + (Z 1 0).im), sq_nonneg (Z 0 0).im,
    sq_nonneg (Z 1 1).im, sq_nonneg (Z 0 1).re, sq_nonneg (Z 1 0).re,
    sq_nonneg (Z 0 1).im, sq_nonneg (Z 1 0).im]

theorem tiny_frame (n : ℕ) (hp : 0 < n) (hn : n ≤ 2) :
    ∃ (k : ℕ) (A : Fin k → Op (Fin n)), (∀ i, (A i).IsHermitian) ∧
      ∀ Z : Op (Fin n), Z.IsHermitian → trace Z = 0 →
        (trace (Z * Z)).re ≤ ∑ j, ‖trace (A j * Z)‖^2 := by
  rcases (show n = 1 ∨ n = 2 by omega) with rfl|rfl
  · refine ⟨0, fun _ => 0, fun _ => isHermitian_zero, ?_⟩
    intro Z _ hz
    have hz' : Z = 0 := by
      ext i j
      fin_cases i
      fin_cases j
      simpa [Matrix.trace] using hz
    simp [hz']
  · exact ⟨4, fourLetters, four_herm, fun Z _ _ => four_frame Z⟩

theorem small_lists (hd : ∀ x, d.dim x ≤ 2) :
    ∃ l : Letters d, Frame 1 l := by
  choose n A hA hf using fun x => tiny_frame (d.dim x) (d.pos x) (hd x)
  refine ⟨⟨n, A, hA⟩, ?_⟩
  intro x Z hZ ht
  rw [one_mul]
  exact hf x Z hZ ht

def singleQubit (x : S) : Sites S :=
  ⟨fun y => if x = y then 2 else 1, by intro y; split <;> decide⟩

theorem single_dim (x y : S) : (singleQubit x).dim y ≤ 2 := by
  simp [singleQubit]
  split <;> decide

theorem single_card (x : S) : Fintype.card (Config (singleQubit x)) = 2 := by
  calc
    _ = ∏ y, Fintype.card (Local (singleQubit x) y) := Fintype.card_pi
    _ = ∏ y : S, if x = y then 2 else 1 :=
      Finset.prod_congr rfl fun y _ => Fintype.card_fin _
    _ = 2 := by rw [Finset.prod_ite_eq]; simp

def emptyTerms (d : Sites S) : Interaction d where
  count := 0
  supp := fun _ => ∅
  term := fun _ => 0
  herm := fun _ => isHermitian_zero
  localTerm := fun i => Fin.elim0 i

theorem empty_energy (d : Sites S) : energy (emptyTerms d) = 0 := by
  simp [energy, emptyTerms]

def changeBasis (e : ι ≃ κ) : Channel ι κ where
  count := 1
  K := fun _ => (1 : Op ι).submatrix e.symm id
  tp := by
    simp only [Fin.sum_univ_one, conjTranspose_submatrix, conjTranspose_one,
      submatrix_mul_equiv, one_mul, submatrix_id_id]

theorem changeBasis_act (e : ι ≃ κ) (A : Op ι) :
    (changeBasis e).act A = A.submatrix e.symm e.symm := by
  change (∑ _j : Fin 1, (1 : Op ι).submatrix e.symm id * A *
    ((1 : Op ι).submatrix e.symm id)ᴴ) = _
  rw [Fin.sum_univ_one, conjTranspose_submatrix, conjTranspose_one]
  have h := submatrix_mul_equiv (1 : Op ι) A e.symm (Equiv.refl ι) id
  simp only [Equiv.coe_refl, one_mul, submatrix_id_id] at h
  rw [h]
  simpa using submatrix_mul_equiv A (1 : Op ι) e.symm (Equiv.refl ι) e.symm

theorem changeBasis_inverse (e : ι ≃ κ) :
    (changeBasis e.symm).act ∘ id ∘ (changeBasis e).act = id := by
  funext A
  ext i j
  simp [changeBasis_act]

theorem bell_trace_square : trace (bell * bell) = 1 := by
  norm_num [bell, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem exact_score (e : Bit ≃ ι) :
    score (changeBasis e) id (changeBasis e.symm) = 1 := by
  rw [score, changeBasis_inverse]
  change (trace (bell*bell)).re = 1
  simp [bell_trace_square]

theorem thermal_change (β : ℝ) (e : Bit ≃ ι) :
    thermal (gibbs β (0 : Op ι)) (changeBasis e) := by
  rw [thermal, changeBasis_act, gibbs_zero, ← Fintype.card_congr e]
  change (2:ℂ)⁻¹ • ((1 : Op Bit).submatrix e.symm e.symm) = _
  rw [Matrix.submatrix_one_equiv]
  norm_num [Bit, ← Complex.coe_smul]

theorem line_nonvacuous : Nonvacuity_statement := by
  intro d₀ L hd hL β a _ ha
  let x : Torus L := (⟨0,hL⟩,⟨0,hL⟩)
  let e := singleQubit x
  obtain ⟨l,hf⟩ := small_lists (d := e) (single_dim x)
  let u : Bit ≃ Config e := (Fintype.equivFinOfCardEq (single_card x)).symm
  let T := fixedFlow (lineCLM a β ha l)
  refine ⟨e, emptyTerms e, l, T, changeBasis u, changeBasis u.symm,
    ?_, empty_energy e, hf, ?_⟩
  · refine ⟨fun i => ⟨(single_dim x i).trans hd, ?_⟩, fun j => Fin.elim0 j⟩
    simp [incidence, emptyTerms]
  · rw [empty_energy]
    have ht := line_evolution a β ha l
    refine ⟨line_markov a β ha l, line_symmetric a β ha l, line_floor a β ha l,
      ht, thermal_change β u, ?_⟩
    change score _ (fixedFlow _ 0) _ = _
    rw [ht.1]
    exact exact_score u

end TwoD
