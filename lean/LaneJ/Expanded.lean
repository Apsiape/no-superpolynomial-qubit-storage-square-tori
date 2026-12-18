import LaneJ.Inputs
import LaneJ.Root

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {s t u v : Finset S} {A B X Y : Alg d}

open Real
set_option maxHeartbeats 1000000
variable {q b M N : ℝ} {k j : ℕ} {D E : ℕ → Finset S}


theorem expanded_nn (h : Expanded d D q A M) : 0 ≤ M := by
  induction h with
  | single => positivity
  | add _ _ ih ij => exact add_nonneg ih ij
  | relax _ he ih => exact ih.trans he

theorem expanded_norm (hq : 0 ≤ q) (h : Expanded d D q A M) : ‖A‖ ≤ M := by
  induction h with
  | single => exact le_mul_of_one_le_left (norm_nonneg _) (one_le_exp_iff.mpr (by positivity))
  | add _ _ ih ij => exact (norm_add_le ..).trans (add_le_add ih ij)
  | relax _ he ih => exact ih.trans he

theorem expanded_adj (h : Expanded d D q A M) : Expanded d D q Aᴴ M := by
  induction h with
  | single j hs =>
    simpa only [Matrix.l2_opNorm_conjTranspose] using Expanded.single (q := q) j (sup_star hs)
  | add _ _ ih ij => rw [conjTranspose_add]; exact .add ih ij
  | relax _ he ih => exact .relax ih he

theorem expanded_one (d : Sites S) (D : ℕ → Finset S) (q : ℝ) :
    Expanded d D q 1 1 := by
  exact .relax (.single 0 (sup_one d _)) (by simpa using product_norm (ι := Config d) (m := 0) (fun _ => 1) (by intro i; exact Fin.elim0 i))

theorem expanded_zero (d : Sites S) (D : ℕ → Finset S) (q : ℝ) :
    Expanded d D q 0 0 := by
  simpa only [norm_zero,mul_zero] using Expanded.single (s := D) (q := q) 0 (sup_zero d _)

theorem expanded_sum {I : Type} {s : Finset I} {X : I → Alg d} {M : I → ℝ}
    (h : ∀ i ∈ s, Expanded d D q (X i) (M i)) :
    Expanded d D q (∑ i ∈ s, X i) (∑ i ∈ s, M i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact expanded_zero ..
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact .add (h a (Finset.mem_insert_self ..))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem expanded_linear (g : Alg d → Alg d) (hg : ∀ X Y, g (X+Y) = g X + g Y)
    {c : ℝ} (hc : 0 ≤ c)
    (hs : ∀ j X, Supported d (D j) X → Expanded d E b (g X) (c * (exp (q*(j:ℝ))*‖X‖)))
    (h : Expanded d D q A M) : Expanded d E b (g A) (c*M) := by
  induction h with
  | single j ht => exact hs j _ ht
  | add _ _ ih ij => rw [hg,mul_add]; exact .add ih ij
  | relax _ he ih => exact ih.relax (mul_le_mul_of_nonneg_left he hc)

theorem expanded_weaker (hb : b ≤ q) (h : Expanded d D q A M) : Expanded d D b A M := by
  induction h with
  | single j hs => exact .relax (.single j hs) (by gcongr)
  | add _ _ ih ij => exact .add ih ij
  | relax _ he ih => exact ih.relax he

theorem expanded_pair (hinc : Monotone D) (_hq : 0 ≤ q)
    (hx : Supported d (D k) X) (hy : Supported d (D j) Y) :
    Expanded d D q (X*Y) ((exp (q*(k:ℝ))*‖X‖)*(exp (q*(j:ℝ))*‖Y‖)) := by
  have hs := sup_mul (supported_mono (hinc (Nat.le_add_right k j)) hx)
    (supported_mono (hinc (Nat.le_add_left j k)) hy)
  apply Expanded.relax (.single (k+j) hs)
  rw [Nat.cast_add,mul_add,exp_add,mul_mul_mul_comm (exp _) ‖X‖]
  exact mul_le_mul_of_nonneg_left (norm_mul_le ..) (by positivity)

theorem expanded_mul (hinc : Monotone D) (hq : 0 ≤ q)
    (hx : Expanded d D q X M) (hy : Expanded d D q Y N) :
    Expanded d D q (X*Y) (M*N) := by
  rw [mul_comm M]
  refine expanded_linear (fun Z => Z*Y) (fun _ _ => add_mul ..) (expanded_nn hy)
    (fun k A ha => ?_) hx
  rw [mul_comm N]
  exact expanded_linear (fun Z => A*Z) (fun _ _ => mul_add ..) (by positivity)
    (fun j B hb => expanded_pair hinc hq ha hb) hy

end TwoD.J
