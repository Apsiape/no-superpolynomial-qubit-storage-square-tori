import LaneJ.Units
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

def twirl (x : S) (X : Alg d) : Alg d :=
  (d.dim x : ℝ)⁻¹ • ∑ a, ∑ b, unitAt d x a b * X * unitAt d x b a

def twirlK (d : Sites S) (x : S) (i : Local d x × Local d x) : Alg d :=
  (Real.sqrt (d.dim x : ℝ))⁻¹ • unitAt d x i.2 i.1

theorem twirl_pull (x : S) (X : Alg d) : twirl x X = pull (twirlK d x) X := by
  have h : (0 : ℝ) ≤ d.dim x := Nat.cast_nonneg _
  simp only [twirl, pull, twirlK, Fintype.sum_prod_type, conjTranspose_smul,
    star_trivial, unit_adj, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_inv,
    Real.mul_self_sqrt h, Finset.smul_sum]

theorem twirl_one (d : Sites S) (x : S) : twirl x (1 : Alg d) = 1 := by
  have hp : (d.dim x : ℝ) ≠ 0 := by exact_mod_cast (d.pos x).ne'
  simp only [twirl, mul_one, unit_mul, ite_true, Finset.sum_const, Finset.card_univ,
    Local, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, ← Finset.smul_sum, unit_sum,
    smul_smul, inv_mul_cancel₀ hp, one_smul]

theorem twirl_norm (x : S) (X : Alg d) : ‖twirl x X‖ ≤ ‖X‖ := by
  rw [twirl_pull]
  exact pull_norm _ (by rw [← twirl_pull,twirl_one]) _

theorem twirl_hc (x : S) {X : Alg d} (h : HC X) : HC (twirl x X) := by
  rw [twirl_pull]
  exact pull_HC _ (by rw [← twirl_pull,twirl_one]) h

theorem twirl_sub (x : S) (X Y : Alg d) : twirl x (X-Y) = twirl x X - twirl x Y := by
  simp only [twirl, mul_sub, sub_mul, Finset.sum_sub_distrib, smul_sub]

theorem twirl_sum {τ : Type} (x : S) (s : Finset τ) (f : τ → Alg d) :
    twirl x (∑ i ∈ s, f i) = ∑ i ∈ s, twirl x (f i) := by
  simp only [twirl_pull,pull,Matrix.mul_sum,Matrix.sum_mul]
  rw [Finset.sum_comm]

theorem twirl_smul (x : S) (c : ℝ) (X : Alg d) : twirl x (c • X) = c • twirl x X := by
  rw [twirl_pull, pull_smul, ← twirl_pull]

theorem twirl_left {x : S} {A : Alg d} (h : Miss x A) (X : Alg d) :
    twirl x (A*X) = A * twirl x X := by
  simp only [twirl, mul_smul_comm, Matrix.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [← mul_assoc, ← (h i j).eq]
  simp only [mul_assoc]

theorem twirl_right {x : S} {A : Alg d} (h : Miss x A) (X : Alg d) :
    twirl x (X*A) = twirl x X * A := by
  simp only [twirl, smul_mul_assoc, Matrix.sum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [← mul_assoc, mul_assoc _ A, (h j i).eq]; simp only [mul_assoc]

theorem twirl_fixed {x : S} {X : Alg d} (hx : Miss x X) : twirl x X = X := by
  simpa [twirl_one] using twirl_left hx 1

theorem twirl_miss (x : S) (X : Alg d) : Miss x (twirl x X) := by
  intro a b
  show twirl x X * unitAt d x a b = unitAt d x a b * twirl x X
  have h1 (i j : Local d x) : unitAt d x i j * X * unitAt d x j i * unitAt d x a b =
      if i = a then unitAt d x i j * X * unitAt d x j b else 0 := by
    rw [mul_assoc, unit_mul, mul_ite, mul_zero]
  have h2 (i j : Local d x) : unitAt d x a b * (unitAt d x i j * X * unitAt d x j i) =
      if i = b then unitAt d x a j * X * unitAt d x j i else 0 := by
    rw [← mul_assoc, ← mul_assoc, unit_mul]
    by_cases h : i = b <;> simp [h, Ne.symm]
  simp only [twirl,smul_mul_assoc,mul_smul_comm,Matrix.sum_mul,Matrix.mul_sum,h1,h2]
  simp

theorem twirl_comm (x y : S) (X : Alg d) : twirl x (twirl y X) = twirl y (twirl x X) := by
  by_cases h : y = x
  · rw [h]
  have hu (i j : Local d y) : Miss x (unitAt d y i j) := fun _ _ => unit_comm h _ _ _ _
  conv_lhs => arg 2; unfold twirl
  simp only [twirl_smul, twirl_sum, twirl_right (hu _ _), twirl_left (hu _ _)]
  rfl

def influence (x : S) (X : Alg d) : ℝ :=
  ∑ a, ∑ b, ‖bracket (unitAt d x a b) X‖

theorem influence_nn (x : S) (X : Alg d) : 0 ≤ influence x X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem twirl_dist (x : S) (X : Alg d) : ‖X - twirl x X‖ ≤ influence x X := by
  have he : X - twirl x X =
      (d.dim x : ℝ)⁻¹ • ∑ a, ∑ b, unitAt d x a b * bracket (unitAt d x b a) X := by
    simp only [bracket, mul_sub, ← mul_assoc, Finset.sum_sub_distrib, smul_sub]
    congr 1
    simpa only [twirl,mul_one, one_mul, smul_mul_assoc, Matrix.sum_mul] using
      (congrArg (fun Z : Alg d => Z * X) (twirl_one d x)).symm
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have ht : (1 : ℝ) ≤ d.dim x := by exact_mod_cast d.pos x
  apply le_trans (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ht))
  rw [influence,Finset.sum_comm (f := fun a b => ‖bracket (unitAt d x a b) X‖)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (unit_norm _ _ _))


def averageOut (s : Finset S) (X : Alg d) := s.toList.foldr twirl X

theorem avg_empty (X : Alg d) : averageOut ∅ X = X := by simp [averageOut]

theorem avg_insert {s : Finset S} {x : S} (hx : x ∉ s) (X : Alg d) :
    averageOut (insert x s) X = twirl x (averageOut s X) := by
  let : LeftCommutative (twirl (d := d)) := ⟨twirl_comm⟩
  exact (Finset.toList_insert hx).foldr_eq (f := twirl) X

theorem avg_norm (s : Finset S) (X : Alg d) : ‖averageOut s X‖ ≤ ‖X‖ := by
  induction s using Finset.induction_on with
  | empty => rw [avg_empty]
  | @insert x s hx ih => rw [avg_insert hx]; exact (twirl_norm _ _).trans ih

theorem avg_hc (s : Finset S) {X : Alg d} (h : HC X) : HC (averageOut s X) := by
  induction s using Finset.induction_on with
  | empty => rwa [avg_empty]
  | @insert x s hx ih => rw [avg_insert hx]; exact twirl_hc _ ih

theorem avg_sub (s : Finset S) (X Y : Alg d) :
    averageOut s (X-Y) = averageOut s X - averageOut s Y := by
  induction s using Finset.induction_on with
  | empty => simp [avg_empty]
  | @insert x s hx ih => simp only [avg_insert hx,ih,twirl_sub]

theorem avg_twirl (s : Finset S) (x : S) (X : Alg d) :
    averageOut s (twirl x X) = twirl x (averageOut s X) := by
  induction s using Finset.induction_on with
  | empty => simp [avg_empty]
  | @insert y s hy ih => rw [avg_insert hy,avg_insert hy,ih,twirl_comm]

theorem avg_comm (s t : Finset S) (X : Alg d) :
    averageOut s (averageOut t X) = averageOut t (averageOut s X) := by
  induction t using Finset.induction_on with
  | empty => simp [avg_empty]
  | @insert y t hy ih => rw [avg_insert hy,avg_insert hy,avg_twirl,ih]

theorem avg_miss {s : Finset S} {x : S} (hx : x ∈ s) (X : Alg d) :
    Miss x (averageOut s X) := by
  rw [← Finset.insert_erase hx, avg_insert (Finset.notMem_erase _ _)]
  exact twirl_miss _ _

theorem avg_support (s : Finset S) (X : Alg d) : Supported d sᶜ (averageOut s X) :=
  support_iff_miss.mpr fun _ hx => avg_miss (by simpa using hx) X

theorem avg_fixed {s : Finset S} {X : Alg d} (h : Supported d sᶜ X) :
    averageOut s X = X := by
  induction s using Finset.induction_on with
  | empty => rw [avg_empty]
  | @insert x s hx ih =>
    rw [avg_insert hx, ih (supported_mono (Finset.compl_subset_compl.mpr
      (Finset.subset_insert _ _)) h)]
    exact twirl_fixed (support_iff_miss.mp h x (by simp))

theorem avg_union (s t : Finset S) (X : Alg d) :
    averageOut s (averageOut t X) = averageOut (s ∪ t) X := by
  induction s using Finset.induction_on with
  | empty => simp [avg_empty]
  | @insert x s hx ih =>
    rw [avg_insert hx, ih, Finset.insert_union]
    by_cases h : x ∈ s ∪ t
    · rw [Finset.insert_eq_of_mem h, twirl_fixed (avg_miss h _)]
    · rw [avg_insert h]

theorem avg_dist (s : Finset S) (X : Alg d) :
    ‖X - averageOut s X‖ ≤ ∑ x ∈ s, influence x X := by
  induction s using Finset.induction_on with
  | empty => simp [avg_empty]
  | @insert x s hx ih =>
    rw [avg_insert hx, Finset.sum_insert hx]
    refine (norm_sub_le_norm_sub_add_norm_sub X (twirl x X) _).trans
      (add_le_add (twirl_dist x X) ?_)
    rw [← twirl_sub]
    exact (twirl_norm _ _).trans ih

theorem local_comm_bound {s : Finset S} {A : Alg d} (ha : Supported d s A) (X : Alg d) :
    ‖bracket A X‖ ≤ 2 * ‖A‖ * ∑ x ∈ s, influence x X := by
  have hc := (supported_prod s _ _ _ ha (avg_support s X)).2 disjoint_compl_right
  have e : bracket A X = bracket A (X-averageOut s X) := by
    rw [bracket,bracket,mul_sub,sub_mul,hc.eq]; abel
  rw [e]
  exact (bracket_norm _ _).trans (mul_le_mul_of_nonneg_left (avg_dist _ _) (by positivity))

end TwoD.J
