import LaneB.Shell
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

theorem avg_add (s : Finset S) (X Y : Alg d) :
    averageOut s (X+Y) = averageOut s X + averageOut s Y := by
  simpa only [avg_neg,sub_neg_eq_add] using avg_sub s X (-Y)

theorem avg_complex (s : Finset S) (c : ℂ) (X : Alg d) :
    averageOut s (c • X) = c • averageOut s X := by
  induction s using Finset.induction_on with
  | empty => rw [avg_empty,avg_empty]
  | @insert x s hx ih =>
    rw [avg_insert hx,ih,avg_insert hx]
    simp only [twirl_pull,pull,mul_smul_comm,smul_mul_assoc,Finset.smul_sum]

def projectOnto (d : Sites S) (s : Finset S) : Alg d →L[ℂ] Alg d :=
  LinearMap.toContinuousLinearMap
    { toFun := averageOut sᶜ
      map_add' := avg_add _
      map_smul' := avg_complex _ }

theorem project_support (s : Finset S) (X : Alg d) : Supported d s (projectOnto d s X) := by
  change Supported d s (averageOut sᶜ X)
  simpa only [compl_compl] using avg_support sᶜ X

theorem project_fixed {s : Finset S} {X : Alg d} (h : Supported d s X) :
    projectOnto d s X = X := avg_fixed (s := sᶜ) (by simpa only [compl_compl])

theorem project_norm (s : Finset S) (X : Alg d) : ‖projectOnto d s X‖ ≤ ‖X‖ :=
  avg_norm _ _

theorem project_inter (s t : Finset S) (X : Alg d) :
    projectOnto d (s ∩ t) X = projectOnto d s (projectOnto d t X) := by
  change averageOut (s ∩ t)ᶜ X = averageOut sᶜ (averageOut tᶜ X)
  rw [avg_union,show (s ∩ t)ᶜ = sᶜ ∪ tᶜ by ext; simp]

theorem inter_bound (s t : Finset S) (X : Alg d) :
    ‖X - projectOnto d (s ∩ t) X‖ ≤ ‖X-projectOnto d s X‖ + ‖X-projectOnto d t X‖ := by
  rw [project_inter]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (projectOnto d s X) _).trans
  rw [← map_sub]
  exact add_le_add le_rfl (project_norm _ _)

end TwoD.B
