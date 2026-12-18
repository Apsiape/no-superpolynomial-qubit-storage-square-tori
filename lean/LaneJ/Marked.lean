import LaneJ.Project
import Mathlib.Analysis.ODE.Gronwall

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {s t u v : Finset S} {A B X Y : Alg d}


open Real Set
set_option maxHeartbeats 1300000
variable {M b : ℝ} {Y' Z : ℝ → Alg d}

theorem mark_max {I : Type} [Fintype I] (r : I → ℕ) (q : ℝ) (j : ℕ) (i : I)
    (hi : j < r i) :
    exp (q*(r i:ℝ)) ≤ ∑ u, if j < r u then exp (q*(r u:ℝ)) else 0 := by
  have he (u : I) (_ : u ∈ Finset.univ) : 0 ≤ if j < r u then exp (q*(r u:ℝ)) else 0 :=
    by split <;> positivity
  simpa only [ite_eq_left hi] using Finset.single_le_sum he (Finset.mem_univ i)

theorem marked_sum (a b : ℝ) :
    HasSum (fun n : ℕ => ((n:ℝ)+1)*b*a^n/((n+1).factorial:ℝ)) (b*exp a) := by
  have hs := (NormedSpace.expSeries_div_hasSum_exp a).mul_left b
  rw [Real.exp_eq_exp_ℝ]
  convert! hs using 1
  funext n
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp

def act (rev : Bool) (H X : Op ι) := if rev then X*H else H*X

theorem act_norm (rev : Bool) (H X : Op ι) : ‖act rev H X‖ ≤ ‖H‖*‖X‖ := by
  cases rev
  · exact norm_mul_le ..
  · rw [mul_comm]; exact norm_mul_le _ _

theorem keep_bound (s : Finset S) (X : Alg d) : ‖keep d s X‖ ≤ ‖X‖ := avg_norm .. 

theorem remove_inner (rev : Bool) (ha : Supported d s A) (X : Alg d) :
    act rev A X - keep d s (act rev A X) = act rev A (X-keep d s X) := by
  cases rev
  · simp only [act,Bool.false_eq_true,ite_false,keep_left ha,mul_sub]
  · simp only [act,ite_true,keep_right ha,sub_mul]

theorem mark_letter (rev : Bool) (H X : Alg d) (ha : Supported d s A) (hA : ‖A‖ ≤ M)
    (hE : ‖H-A‖ ≤ b) :
    ‖act rev H X - keep d s (act rev H X)‖ ≤ M*‖X-keep d s X‖ + 2*b*‖X‖ := by
  have he : act rev H X = act rev A X + act rev (H-A) X := by
    cases rev <;> simp [act,sub_mul,mul_sub]
  rw [he,map_add,add_sub_add_comm,remove_inner rev ha]
  apply (norm_add_le ..).trans
  refine add_le_add ((act_norm ..).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))) ?_
  have h1 := (act_norm rev (H-A) X).trans (mul_le_mul_of_nonneg_right hE (norm_nonneg _))
  apply (norm_sub_le ..).trans
  linarith [keep_bound s (act rev (H-A) X)]

theorem ode_bound {V W : ℝ → Alg d} (hm : 1 ≤ M) (hb : 0 ≤ b) (hx : V 0 = 0)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt V (W t) t)
    (hv : ∀ t ∈ Ico (0:ℝ) 1, ‖W t‖ ≤ M * ‖V t‖ + b) :
    ‖V 1‖ ≤ b * exp M := by
  have hc : ContinuousOn V (Icc (0:ℝ) 1) := fun t ht =>
    (hd t ht).continuousAt.continuousWithinAt
  have he := norm_le_gronwallBound_of_norm_deriv_right_le hc
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (show ‖V 0‖ ≤ 0 by rw [hx,norm_zero]) hv 1 (by simp)
  have hm' : 0 < M := by linarith
  simp only [gronwallBound_of_K_ne_0 hm'.ne',sub_zero,mul_one,zero_mul,zero_add] at he
  exact he.trans (mul_le_mul (div_le_self hb hm) (sub_le_self _ zero_le_one)
    (sub_nonneg.mpr (one_le_exp_iff.mpr hm'.le)) hb)

theorem ode_unweighted {H : ℝ → Alg d} {rev : Bool} (hx : Z 0 = 1)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt Z (act rev (H t) (Z t)) t)
    (hm : ∀ t ∈ Icc (0:ℝ) 1, ‖H t‖ ≤ M) (hm0 : 0 ≤ M) (t : ℝ) (ht : t ∈ Icc 0 1) :
    ‖Z t‖ ≤ exp M := by
  have hc : ContinuousOn Z (Icc (0:ℝ) 1) := fun x hx =>
    (hd x hx).continuousAt.continuousWithinAt
  have h1 : ‖Z 0‖ ≤ 1 := by
    rw [hx]
    simpa using product_norm (ι := Config d) (m := 0) (fun _ => 1) (by intro i; exact Fin.elim0 i)
  have he := norm_le_gronwallBound_of_norm_deriv_right_le (K := M) (ε := 0) hc
    (f' := fun u => act rev (H u) (Z u))
    (fun u hu => (hd u (Ico_subset_Icc_self hu)).hasDerivWithinAt) h1
    (fun u hu => (act_norm ..).trans (by rw [add_zero]; exact mul_le_mul_of_nonneg_right (hm u (Ico_subset_Icc_self hu)) (norm_nonneg _))) t ht
  rw [gronwallBound_ε0,one_mul,sub_zero] at he
  exact he.trans (exp_le_exp.mpr (mul_le_of_le_one_right hm0 ht.2))

theorem ode_mark {H : ℝ → Alg d} {rev : Bool} (hx : Z 0 = 1)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt Z (act rev (H t) (Z t)) t)
    (hm : ∀ t ∈ Icc (0:ℝ) 1, ‖H t‖ ≤ M) (hm0 : 1 ≤ M) (hb : 0 ≤ b)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, ∃ A, Supported d s A ∧ ‖A‖ ≤ M ∧ ‖H t-A‖ ≤ b) :
    ‖Z 1-keep d s (Z 1)‖ ≤ 2*b*exp (2*M) := by
  let p := (keep d s).toContinuousLinearMap
  let V (x : ℝ) := Z x - p (Z x)
  let W (x : ℝ) := act rev (H x) (Z x)
  have hv : V 0 = 0 := sub_eq_zero.mpr (keep_fixed (show Supported d s (Z 0) by rw [hx]; exact sup_one ..)).symm
  have hd' (x : ℝ) (he : x ∈ Icc 0 1) : HasDerivAt V (W x - p (W x)) x :=
    (hd x he).sub (p.hasFDerivAt.comp_hasDerivAt x (hd x he))
  have hf (x : ℝ) (he : x ∈ Ico 0 1) :
      ‖W x - p (W x)‖ ≤ M*‖V x‖ + 2*b*exp M := by
    have ht := Ico_subset_Icc_self he
    obtain ⟨A,ha,hA,he'⟩ := hs x ht
    apply (mark_letter rev (H x) (Z x) ha hA he').trans
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (ode_unweighted hx hd hm (by linarith) x ht) (by positivity))
  have he := ode_bound hm0 (by positivity) hv hd' hf
  rw [mul_assoc (2*b),← exp_add,← two_mul] at he
  exact he

end TwoD.J
