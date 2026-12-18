import LaneB.Layers
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

theorem slope_product {f w : ℝ → ℝ} {x v a : ℝ} (hf : UpperSlope f x v)
    (hw : HasDerivAt w a x) (hn : ∀ t, 0 ≤ w t) :
    UpperSlope (fun t => w t * f t) x (a * f x + w x * v) := by
  obtain ⟨g,hg,bg⟩ := hf
  have ht : Tendsto w (𝓝[>] x) (𝓝 (w x)) := hw.continuousAt.continuousWithinAt
  refine ⟨_, ((hw.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x)).mul_const (f x)).add (ht.mul hg), ?_⟩
  filter_upwards [bg] with y hy
  rw [slope,smul_eq_mul,vsub_eq_sub]
  have hn0 := hn y
  linear_combination w y * hy

def exponent (q c b t : ℝ) := q+c*(b-t)

theorem layer_deriv {f : ℝ → Alg d} {x : ℝ} {Y : Alg d} (hf : HasDerivAt f Y x)
    (p : S → ℕ) (m : ℕ) :
    HasDerivAt (fun t => layer d p m (f t)) (layer d p m Y) x :=
  ((layer d p m).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x hf

def layerRate (p : S → ℕ) (N : ℕ) (q c : ℝ) (X Y : Alg d) :=
  ∑ n ∈ Finset.range (N+1), (Real.exp (q*n) * (-c*n) * ‖layer d p n X‖ +
    Real.exp (q*n) * ‖layer d p n Y‖)

theorem layer_slope {f : ℝ → Alg d} {x : ℝ} {Y : Alg d} (hf : HasDerivAt f Y x)
    (p : S → ℕ) (N : ℕ) (q c b : ℝ) :
    UpperSlope (fun t => layerWeight p N (exponent q c b t) (f t))
      x (layerRate p N (exponent q c b x) c (f x) Y) := by
  unfold layerWeight layerRate
  refine slope_sum _ (fun (n : ℕ) t => Real.exp (exponent q c b t*n) * ‖layer d p n (f t)‖) _ _ ?_
  intro n _
  have he : HasDerivAt (exponent q c b) (-c) x := by
    convert! (((hasDerivAt_id' x).const_sub b).const_mul c).const_add q using 1
    ring
  exact slope_product (slope_norm (layer_deriv hf p n)) (he.mul_const (n:ℝ)).exp
    (fun _ => (Real.exp_pos _).le)


def Controlled (p : S → ℕ) (N : ℕ) (r c k : ℝ) (A : Alg d →L[ℝ] Alg d) : Prop :=
  ∀ m : ℕ, ∀ X, Supported d (zone p m) X →
    layerWeight p N r (A X) ≤ (k + c*m) * (Real.exp (r*m) * ‖X‖)

theorem drift_bound_layers {p : S → ℕ} {N : ℕ} {r c k : ℝ} {A : Alg d →L[ℝ] Alg d}
    (hp : ∀ x, p x ≤ N) (ha : Controlled p N r c k A) (X : Alg d) :
    layerRate p N r c X (A X) ≤ k * layerWeight p N r X := by
  have h1 : layerWeight p N r (A X) ≤ ∑ m ∈ Finset.range (N+1),
      (k + c*m) * (Real.exp (r*m) * ‖layer d p m X‖) := by
    conv_lhs => arg 4; arg 2; rw [← layer_exact hp X]
    rw [map_sum]
    exact (layers_triangle _ _ _ _ _).trans
      (Finset.sum_le_sum fun m _ => ha m _ (layer_support p m X))
  rw [layerRate,Finset.sum_add_distrib]
  apply (add_le_add le_rfl h1).trans_eq
  rw [← Finset.sum_add_distrib,layerWeight,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem layer_path {p : S → ℕ} {N : ℕ} {c k a b q : ℝ} {f : ℝ → Alg d}
    (hp : ∀ x, p x ≤ N) (hab : a ≤ b) (hc : 0 ≤ c)
    (hf : ContinuousOn f (Set.Icc a b)) (cuts : Finset ℝ)
    (h : ∀ t ∈ Set.Ioo a b, t ∉ cuts → ∃ A : Alg d →L[ℝ] Alg d,
      HasDerivAt f (A (f t)) t ∧ ∀ r ∈ Set.Icc q (q+c*(b-a)), Controlled p N r c k A) :
    layerWeight p N q (f b) ≤ layerWeight p N (q+c*(b-a)) (f a) * Real.exp (k*(b-a)) := by
  let g := fun t => layerWeight p N (exponent q c b t) (f t)
  have hg : ContinuousOn g (Set.Icc a b) := by
    unfold g layerWeight exponent
    exact continuousOn_finsetSum _ fun n _ =>
      ContinuousOn.mul (by fun_prop) (((layer d p n).continuous.comp_continuousOn hf).norm)
  have hd (t : ℝ) (ht : t ∈ Set.Ioo a b) (ht' : t ∉ cuts) :
      ∃ v, UpperSlope g t v ∧ v ≤ k * g t := by
    obtain ⟨A,ha,hb⟩ := h t ht ht'
    have he : exponent q c b t ∈ Set.Icc q (q+c*(b-a)) :=
      ⟨le_add_of_nonneg_right (mul_nonneg hc (sub_nonneg.mpr ht.2.le)),
       add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_left ht.1.le _) hc)⟩
    exact ⟨_,layer_slope ha p N q c b,drift_bound_layers hp (hb _ he) _⟩
  simpa only [g,exponent,sub_self,mul_zero,add_zero] using piecewise_gronwall cuts hab hg hd

end TwoD.B
