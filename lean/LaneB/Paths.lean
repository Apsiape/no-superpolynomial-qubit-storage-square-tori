import LaneB.Twirl
import LaneB.Wave
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

def weighted (w : S → ℝ) (X : Alg d) : ℝ := ∑ x, w x * influence x X

def drift (x : S) (H X : Alg d) : ℝ :=
  ∑ a, ∑ b, ‖bracket (bracket (unitAt d x a b) H) X‖

theorem unit_supported (x : S) (a b : Local d x) :
    Supported d {x} (unitAt d x a b) := by
  refine support_iff_miss.mpr fun y hy i j => unit_comm ?_ _ _ _ _
  exact Ne.symm (by simpa using hy)

theorem supported_bracket {A B : Alg d} {s : Finset S} (ha : Supported d s A)
    (hb : Supported d s B) : Supported d s (bracket A B) := by
  refine support_iff_miss.mpr fun x hx i j => ?_
  have a := support_iff_miss.mp ha x hx i j
  have b := support_iff_miss.mp hb x hx i j
  exact (a.mul_left b).sub_left (b.mul_left a)

def flux (h : Interaction d) (x : S) (i : Fin h.count) :=
  if x ∈ h.supp i then 4 * (d.dim x : ℝ)^2 * ‖h.term i‖ else 0

theorem flux_nn (h : Interaction d) (x : S) (i : Fin h.count) : 0 ≤ flux h x i := by
  rw [flux]; split <;> positivity

theorem drift_bound (x : S) (h : Interaction d) (X : Alg d) :
    drift x (energy h) X ≤
    ∑ i, flux h x i * ∑ y ∈ h.supp i, influence y X := by
  have he (U : Alg d) :
      bracket (bracket U (energy h)) X = ∑ i, bracket (bracket U (h.term i)) X := by
    simp only [bracket, energy, Matrix.mul_sum, Matrix.sum_mul, mul_sub, sub_mul,
      Finset.sum_sub_distrib]
  unfold drift
  simp_rw [he]
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => norm_sum_le _ _).trans ?_
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : Supported d (h.supp i) (h.term i) := h.localTerm i
  rw [flux]
  split
  · next hx =>
    let q := ∑ y ∈ h.supp i, influence y X
    have hn : 0 ≤ q := Finset.sum_nonneg fun y _ => influence_nn _ _
    have hf (a b : Local d x) :
        ‖bracket (bracket (unitAt d x a b) (h.term i)) X‖ ≤ 4 * ‖h.term i‖ * q := by
      have hu := supported_mono (Finset.singleton_subset_iff.mpr hx) (unit_supported x a b)
      apply (local_comm_bound (supported_bracket hu hi) X).trans
      apply mul_le_mul_of_nonneg_right _ hn
      have hb := bracket_norm (unitAt d x a b) (h.term i)
      nlinarith [mul_le_mul_of_nonneg_right (unit_norm x a b) (norm_nonneg (h.term i))]
    refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hf a b).trans_eq ?_
    simp only [Finset.sum_const,Finset.card_univ,Local,Fintype.card_fin,nsmul_eq_mul,q]
    ring
  · next hx =>
    have hc (a b : Local d x) : bracket (unitAt d x a b) (h.term i) = 0 := by
      rw [bracket, (support_iff_miss.mp hi x hx a b).symm.eq, sub_self]
    simp [hc,show ∀ Z : Alg d, bracket 0 Z = 0 by simp [bracket]]

def Velocity (h : Interaction d) (w : S → ℝ) (K : ℝ) : Prop :=
  ∀ y, (∑ i with y ∈ h.supp i, ∑ x, w x * flux h x i) ≤ K * w y

theorem weighted_drift (w : S → ℝ) (hw : ∀ x, 0 ≤ w x)
    (h : Interaction d) (X : Alg d) {K : ℝ} (hv : Velocity h w K) :
    (∑ x, w x * drift x (energy h) X) ≤ K * weighted w X := by
  refine (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (drift_bound x h X) (hw x)).trans ?_
  simp only [Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  have he (i : Fin h.count) : (∑ x, ∑ y ∈ h.supp i, w x * flux h x i * influence y X) =
      ∑ y, if y ∈ h.supp i then (∑ x, w x * flux h x i) * influence y X else 0 := by
    rw [Finset.sum_comm,← Finset.sum_filter]
    simp [Finset.sum_mul]
  simp_rw [he]
  rw [Finset.sum_comm,weighted,Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← Finset.sum_filter,← Finset.sum_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hv y) (influence_nn y X)

theorem weighted_slope {H : Alg d} (hh : H.IsHermitian) {f : ℝ → Alg d} {t : ℝ}
    (hf : HasDerivAt f (Complex.I • bracket H (f t)) t)
    (w : S → ℝ) (hw : ∀ x, 0 ≤ w x) :
    UpperSlope (fun u => weighted w (f u)) t (∑ x, w x * drift x H (f t)) :=
  slope_sum _ (fun x u => w x * influence x (f u)) _ _ fun x _ =>
    slope_scale (slope_sum _ (fun a u => ∑ b, ‖bracket (unitAt d x a b) (f u)‖) _ _ fun a _ =>
      slope_sum _ (fun b u => ‖bracket (unitAt d x a b) (f u)‖) _ _ fun b _ =>
        wave_comm_slope hh hf (unitAt d x a b)) (hw x)

theorem weighted_cont (w : S → ℝ) {f : ℝ → Alg d} {s : Set ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun u => weighted w (f u)) s := by
  unfold weighted influence bracket
  fun_prop

theorem weighted_growth {f : ℝ → Alg d} {a b K : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (w : S → ℝ) (hw : ∀ x, 0 ≤ w x)
    (cuts : Finset ℝ) (hh : ∀ t ∈ Set.Ioo a b, t ∉ cuts →
      ∃ h : Interaction d, Velocity h w K ∧
        HasDerivAt f (Complex.I • bracket (energy h) (f t)) t) :
    weighted w (f b) ≤ weighted w (f a) * Real.exp (K * (b-a)) := by
  apply piecewise_gronwall cuts hab (weighted_cont w hf)
  intro t ht hc
  obtain ⟨h,hv,hd⟩ := hh t ht hc
  exact ⟨_,weighted_slope (energy_hermitian h) hd w hw, weighted_drift w hw h _ hv⟩

end TwoD.B
