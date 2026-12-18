import LaneB.Boundary
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {τ : Type} [DecidableEq τ]

theorem avg_bimodule {s : Finset S} {A : Alg d} (h : Supported d sᶜ A) (X : Alg d) :
    averageOut s (A*X) = A*averageOut s X ∧
    averageOut s (X*A) = averageOut s X*A := by
  induction s using Finset.induction_on with
  | empty => simp [avg_empty]
  | @insert x s hx ih =>
    have ht : Miss x A := support_iff_miss.mp h x (by simp)
    have hs : Supported d sᶜ A := supported_mono
      (fun _ hy => Finset.mem_compl.mpr fun h => Finset.mem_compl.mp hy (Finset.mem_insert_of_mem h)) h
    obtain ⟨h1,h2⟩ := ih hs
    simp only [avg_insert hx,h1,h2,twirl_left ht,twirl_right ht,and_self]

theorem diff_bracket {s : Finset S} {A : Alg d} (h : Supported d sᶜ A) (X : Alg d) :
    boundaryDiff d s (bracket A X) = bracket A (boundaryDiff d s X) := by
  obtain ⟨h1,h2⟩ := avg_bimodule h X
  rw [diff_apply,bracket,avg_sub,h1,h2,bracket,diff_apply,mul_sub,sub_mul]
  abel

theorem marked_bracket {E : τ → Finset S} {I : Finset τ} {A : Alg d}
    (h : ∀ i ∈ I, Supported d (E i)ᶜ A) (X : Alg d) :
    marked d E I (bracket A X) = bracket A (marked d E I X) := by
  induction I using Finset.induction_on with
  | empty => rw [marked_empty,marked_empty]
  | @insert i I hi ih =>
    rw [marked_add _ hi,marked_add _ hi,ih fun j hj => h j (Finset.mem_insert_of_mem hj),
      diff_bracket (h i (Finset.mem_insert_self _ _))]

theorem diff_residual {s : Finset S} {A : Alg d} {b : ℝ} (h : ‖A-averageOut s A‖ ≤ b)
    (X : Alg d) :
    ‖boundaryDiff d s (bracket A X) - bracket A (boundaryDiff d s X)‖ ≤ 4*b*‖X‖ := by
  let D := A-averageOut s A
  have e : boundaryDiff d s (bracket A X) - bracket A (boundaryDiff d s X) =
      bracket D (averageOut s X) - averageOut s (bracket D X) := by
    have k := avg_bimodule (avg_support s A) X
    simp only [D,diff_apply,bracket,mul_sub,sub_mul,avg_sub,k.1,k.2]
    abel
  rw [e]
  have hn := (norm_nonneg _).trans h
  have h1 : ‖bracket D (averageOut s X)‖ ≤ 2*b*‖X‖ :=
    (bracket_norm _ _).trans (mul_le_mul (by gcongr) (avg_norm _ _) (norm_nonneg _) (by positivity))
  have h2 : ‖averageOut s (bracket D X)‖ ≤ 2*b*‖X‖ :=
    (avg_norm _ _).trans ((bracket_norm _ _).trans
      (mul_le_mul_of_nonneg_right (by gcongr) (norm_nonneg _)))
  exact (norm_sub_le _ _).trans (by linarith)

theorem marked_residual {E : τ → Finset S} {I : Finset τ} {A : Alg d}
    {i : τ} (hi : i ∈ I) (h : ∀ j ∈ I, j ≠ i → Supported d (E j)ᶜ A)
    {b : ℝ} (hb : ‖A-averageOut (E i) A‖ ≤ b) (X : Alg d) :
    ‖marked d E I (bracket A X) - bracket A (marked d E I X)‖ ≤
      4*b*‖marked d E (I.erase i) X‖ := by
  have e (Y : Alg d) : marked d E I Y = boundaryDiff d (E i) (marked d E (I.erase i) Y) := by
    simpa only [Finset.insert_erase hi] using marked_add E (Finset.notMem_erase i I) Y
  have g : ∀ j ∈ I.erase i, Supported d (E j)ᶜ A :=
    fun j hj => h j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1
  rw [e,e X,marked_bracket g]
  exact diff_residual hb _


end TwoD.B
