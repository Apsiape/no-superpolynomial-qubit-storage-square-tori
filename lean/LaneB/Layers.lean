import LaneB.Averages
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

def zone (p : S → ℕ) (m : ℕ) := Finset.univ.filter fun x => p x ≤ m

theorem mem_zone {p : S → ℕ} {m : ℕ} {x : S} : x ∈ zone p m ↔ p x ≤ m := by
  simp [zone]

theorem zone_mono (p : S → ℕ) {m n : ℕ} (h : m ≤ n) : zone p m ⊆ zone p n :=
  fun _ hx => mem_zone.mpr ((mem_zone.mp hx).trans h)

def layer (d : Sites S) (p : S → ℕ) : ℕ → Alg d →L[ℂ] Alg d
  | 0 => projectOnto d (zone p 0)
  | m+1 => projectOnto d (zone p (m+1)) - projectOnto d (zone p m)

theorem layer_support (p : S → ℕ) (m : ℕ) (X : Alg d) :
    Supported d (zone p m) (layer d p m X) := by
  cases m with
  | zero => exact project_support _ _
  | succ m =>
    exact supported_sub (project_support _ _) (supported_mono (zone_mono p (Nat.le_succ _))
      (project_support _ _))

theorem layer_norm (p : S → ℕ) (m : ℕ) (X : Alg d) :
    ‖layer d p m X‖ ≤ 2 * ‖X‖ := by
  rw [two_mul]
  cases m with
  | zero => exact (project_norm _ _).trans (le_add_of_nonneg_right (norm_nonneg _))
  | succ m => exact (norm_sub_le _ _).trans (add_le_add (project_norm _ _) (project_norm _ _))

theorem layer_vanish {p : S → ℕ} {m n : ℕ} {X : Alg d}
    (h : Supported d (zone p m) X) (hn : m < n) : layer d p n X = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [layer,_root_.sub_apply,project_fixed (supported_mono (zone_mono p hn.le) h),
      project_fixed (supported_mono (zone_mono p (Nat.le_of_lt_succ hn)) h),sub_self]

theorem layer_sum (p : S → ℕ) (m : ℕ) (X : Alg d) :
    ∑ n ∈ Finset.range (m+1), layer d p n X = projectOnto d (zone p m) X := by
  induction m with
  | zero => simp [layer]
  | succ m ih =>
    rw [Finset.sum_range_succ,ih,layer,_root_.sub_apply,add_sub_cancel]

theorem layer_exact {p : S → ℕ} {N : ℕ} (h : ∀ x, p x ≤ N) (X : Alg d) :
    ∑ n ∈ Finset.range (N+1), layer d p n X = X := by
  rw [layer_sum]
  apply project_fixed
  exact support_iff_miss.mpr (fun x hx => (hx (mem_zone.mpr (h x))).elim)

def layerWeight (p : S → ℕ) (N : ℕ) (q : ℝ) (X : Alg d) :=
  ∑ n ∈ Finset.range (N+1), Real.exp (q*n) * ‖layer d p n X‖

theorem layer_initial {p : S → ℕ} (N : ℕ) (q : ℝ) {X : Alg d}
    (h : Supported d (zone p 0) X) : layerWeight p N q X = ‖X‖ := by
  rw [layerWeight,Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp only [layer,project_fixed h,Nat.cast_zero,mul_zero,Real.exp_zero,one_mul]
  · intro n _ hn
    rw [layer_vanish h (Nat.pos_of_ne_zero hn),norm_zero,mul_zero]

theorem sum_weight {q : ℝ} (hq : 1 ≤ q) (m : ℕ) :
    ∑ n ∈ Finset.range (m+1), Real.exp (q*n) ≤ 2 * Real.exp (q*m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, two_mul (Real.exp (q*((m+1:ℕ):ℝ)))]
    apply add_le_add_left
    apply ih.trans
    rw [Nat.cast_succ,mul_add,mul_one,Real.exp_add,mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp q]) (Real.exp_pos _).le

theorem layer_bound {p : S → ℕ} {q : ℝ} (hq : 1 ≤ q) {X : Alg d}
    {m : ℕ} (h : Supported d (zone p m) X) (N : ℕ) :
    layerWeight p N q X ≤ 4 * Real.exp (q*m) * ‖X‖ := by
  let f (n : ℕ) := Real.exp (q*n) * ‖layer d p n X‖
  have he : ∑ n ∈ Finset.range (N+1), f n =
      ∑ n ∈ Finset.range (min N m+1), f n := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i hi hni
    simp only [Finset.mem_range] at hi hni
    unfold f
    rw [layer_vanish h (by omega),norm_zero,mul_zero]
  apply he.le.trans
  apply le_trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (layer_norm p i X) (Real.exp_pos (q*i)).le)
  rw [← Finset.sum_mul]
  have hh := (sum_weight hq (min N m)).trans (show 2 * Real.exp (q*↑(min N m)) ≤
      2 * Real.exp (q*m) by
      have : 0 ≤ q := by linarith
      gcongr; exact min_le_right _ _)
  apply (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 2 * ‖X‖)).trans_eq
  ring

theorem layers_triangle {τ : Type} (s : Finset τ) (f : τ → Alg d)
    (p : S → ℕ) (N : ℕ) (q : ℝ) :
    layerWeight p N q (∑ i ∈ s, f i) ≤ ∑ i ∈ s, layerWeight p N q (f i) := by
  unfold layerWeight
  rw [Finset.sum_comm (s := s)]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [map_sum,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le

end TwoD.B
