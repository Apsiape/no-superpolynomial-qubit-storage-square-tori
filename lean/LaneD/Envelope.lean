import LaneD.Nonvacuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.LocallyConvex.Separation

noncomputable section
open MeasureTheory Filter Topology Set
open scoped Classical NNReal
namespace TwoD.D

variable {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option linter.unusedSectionVars false

/-- The two summands in the product difference require only submultiplicativity. -/
theorem ac_product {f g : ℝ → E} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun t => f t * g t) a b := by
  obtain ⟨C, hC⟩ := hf.exists_bound
  obtain ⟨D, hD⟩ := hg.exists_bound
  unfold AbsolutelyContinuousOnInterval at hf hg
  apply squeeze_zero' ?_ ?_ (by simpa using (hg.const_mul C).add (hf.const_mul D))
  · exact Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg
  rw [eventually_inf_principal]
  filter_upwards with (n,I) hn
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  gcongr with i hi
  refine (dist_triangle _ (f (I i).1 * g (I i).2) _).trans ?_
  simp only [AbsolutelyContinuousOnInterval.disjWithin,mem_ofPred_eq] at hn
  simp only [dist_eq_norm, ← mul_sub, ← sub_mul]
  exact add_le_add ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    (hC _ (hn.left i hi).left) (norm_nonneg _))) ((norm_mul_le _ _).trans
    ((mul_le_mul_of_nonneg_left (hD _ (hn.left i hi).right) (norm_nonneg _)).trans_eq
     (mul_comm _ _)))

theorem apply_derivative {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (l : F →L[ℝ] G) {p : ℝ → F} {t : ℝ} {v : F} (h : HasDerivAt p v t) :
    HasDerivAt (l ∘ p) (l v) t :=
  l.hasFDerivAt.comp_hasDerivAt t h

theorem ac_zero {f : ℝ → F} {a b : ℝ} (hab : a ≤ b)
    (h : AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt f 0 t) : f a = f b := by
  rw [restrict_Ioo_eq_restrict_Icc, ← uIcc_of_le hab, ae_restrict_iff' measurableSet_uIcc] at hd
  obtain ⟨c,hc⟩ := h.const_of_ae_hasDerivAt_zero hd
  exact (hc _ left_mem_uIcc).trans (hc _ right_mem_uIcc).symm

theorem constant_product {p q : ℝ → E} {a b : ℝ}
    (hab : a ≤ b) (hp : AbsolutelyContinuousOnInterval p a b)
    (hq : AbsolutelyContinuousOnInterval q a b)
    (hd : ∀ᵐ t ∂volume.restrict (Ioo a b), ∃ A : E,
      HasDerivAt p (-(p t * A)) t ∧ HasDerivAt q (A * q t) t) :
    p a * q a = p b * q b := by
  refine ac_zero (F := E) (f := fun s => p s * q s) hab
    (ac_product (E := E) hp hq) ?_
  filter_upwards [hd] with t ht
  obtain ⟨A,h1,h2⟩ := ht
  simpa only [neg_mul,mul_assoc,neg_add_cancel,add_neg_cancel] using h1.fun_mul h2

theorem ac_decrease {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ t ∂volume.restrict (Ioo a b), DifferentiableAt ℝ f t → deriv f t ≤ 0) :
    f b ≤ f a := by
  rw [← sub_nonpos, ← h.integral_deriv_eq_sub, intervalIntegral.integral_of_le hab,
    ← restrict_Ioo_eq_restrict_Ioc]
  apply setIntegral_nonpos_of_ae_restrict
  have he := h.ae_differentiableAt
  rw [uIcc_of_le hab, ← ae_restrict_iff' measurableSet_Icc, ← restrict_Ioo_eq_restrict_Icc] at he
  filter_upwards [hd,he] with t ht he' using ht he'

theorem right_compare {f g : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : HasDerivAt g 0 t)
    (he : f t = g t) (h : ∀ s > t, f s ≤ g s) : deriv f t ≤ 0 := by
  refine le_of_tendsto_of_tendsto hf.hasDerivAt.tendsto_slope_zero_right
    hg.tendsto_slope_zero_right ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hpos : 0 < r := hr
  rw [he, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (h _ (lt_add_of_pos_right t hpos)) le_rfl)
    (inv_nonneg.mpr hpos.le)

/-- The transported functional is stationary to first order when the frozen forward
semigroup is composed on the right of the backward propagator. -/
theorem frozen_cancel {P : ℝ → E} {A : E} {t : ℝ}
    (hd : HasDerivAt P (-(P t * A)) t) :
    HasDerivAt (fun s => P s * NormedSpace.exp ((s-t) • A)) 0 t := by
  simpa [NormedSpace.exp_zero] using hd.fun_mul (forward_exp A t t)

theorem lower_envelope {K : Set (E →L[ℝ] ℝ)} (hc : IsCompact K) (hne : K.Nonempty) :
    ∃ f : E → ℝ, (∃ B : ℝ≥0, LipschitzWith B f) ∧
      ∀ x, ∃ l ∈ K, f x = l x ∧ ∀ m ∈ K, f x ≤ m x := by
  have hm (x : E) := hc.exists_isMinOn hne
    (show Continuous (fun l : E →L[ℝ] ℝ => l x) by fun_prop).continuousOn
  choose l hl hmin using hm
  let f := fun x => l x x
  obtain ⟨B,hB⟩ := hc.isBounded.exists_norm_le
  have low (x y : E) : f x - f y ≤ |B| * ‖x-y‖ := by
    calc
      _ ≤ l y x - l y y := sub_le_sub (hmin x (hl y)) le_rfl
      _ = l y (x-y) := (map_sub _ _ _).symm
      _ ≤ ‖l y‖ * ‖x-y‖ := (le_abs_self _).trans ((l y).le_opNorm _)
      _ ≤ _ := mul_le_mul_of_nonneg_right ((hB _ (hl y)).trans (le_abs_self _)) (norm_nonneg _)
  refine ⟨f, ⟨⟨|B|,abs_nonneg _⟩, LipschitzWith.of_dist_le_mul fun x y => ?_⟩,
    fun x => ⟨l x, hl x, rfl, fun _ h => hmin x h⟩⟩
  rw [Real.dist_eq, dist_eq_norm]
  exact abs_sub_le_iff.mpr ⟨low x y, by rw [norm_sub_rev]; exact low y x⟩

/-- The set of tests is compact and preserved under the frozen forward motions.
No global or local essential bound on the instantaneous generators is needed. -/
theorem backward_min {K : Set (E →L[ℝ] ℝ)} (hc : IsCompact K) (hne : K.Nonempty)
    {P : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hp : AbsolutelyContinuousOnInterval P a b)
    (hd : ∀ᵐ t ∂volume.restrict (Ioo a b), ∃ A : E,
      HasDerivAt P (-(P t * A)) t ∧ ∀ r ≥ (0:ℝ), ∀ l ∈ K,
        ∃ m ∈ K, ∀ Q, m Q = l (Q * NormedSpace.exp (r • A)))
    (l : E →L[ℝ] ℝ) (hl : l ∈ K) : ∃ m ∈ K, m (P b) ≤ l (P a) := by
  obtain ⟨f,⟨B,hf⟩,hmin⟩ := lower_envelope hc hne
  obtain ⟨m,hm,he,_⟩ := hmin (P b)
  refine ⟨m,hm,?_⟩
  rw [← he]
  obtain ⟨_,_,_,ha⟩ := hmin (P a)
  refine le_trans ?_ (ha l hl)
  apply ac_decrease hab (hf.comp_absolutelyContinuousOnInterval hp)
  filter_upwards [hd] with t ht
  intro hdiff
  obtain ⟨A,hA,hstable⟩ := ht
  obtain ⟨k,hk,hf',htest⟩ := hmin (P t)
  let g := fun s => k (P s * NormedSpace.exp ((s-t) • A))
  have hg : HasDerivAt g 0 t := by
    simpa only [map_zero, _root_.zero_apply, add_zero, zero_add] using
      (hasDerivAt_const t k).clm_apply (frozen_cancel hA)
  refine right_compare hdiff hg ?_ ?_
  · simp [g, NormedSpace.exp_zero, hf']
  · intro s hs
    obtain ⟨n,hn,hval⟩ := hstable (s-t) (sub_nonneg.mpr hs.le) k hk
    obtain ⟨_,_,_,hs'⟩ := hmin (P s)
    exact (hs' n hn).trans_eq (hval (P s))

theorem transport_min {K : Set F} (hc : IsCompact K) {x : F} (hx : x ∈ K)
    (l : F →L[ℝ] E →L[ℝ] ℝ) {P : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hp : AbsolutelyContinuousOnInterval P a b) (hi : P b = 1)
    (hd : ∀ᵐ t ∂volume.restrict (Ioo a b), ∃ A : E,
      HasDerivAt P (-(P t * A)) t ∧ ∀ r ≥ (0:ℝ), ∀ y ∈ K,
        ∃ z ∈ K, ∀ Q, l z Q = l y (Q * NormedSpace.exp (r • A))) :
    ∃ y ∈ K, l y 1 ≤ l x (P a) := by
  have hsub : ∀ᵐ t ∂volume.restrict (Ioo a b), ∃ A : E,
      HasDerivAt P (-(P t * A)) t ∧ ∀ r ≥ (0:ℝ), ∀ k ∈ l '' K,
        ∃ m ∈ l '' K, ∀ Q, m Q = k (Q * NormedSpace.exp (r • A)) := by
    filter_upwards [hd] with t ht
    obtain ⟨A,hA,hk⟩ := ht
    refine ⟨A,hA,?_⟩
    rintro r hr _ ⟨y,hy,rfl⟩
    obtain ⟨z,hz,he⟩ := hk r hr y hy
    exact ⟨_,mem_image_of_mem _ hz,he⟩
  have hmem : l x ∈ l '' K := mem_image_of_mem _ hx
  obtain ⟨_,⟨y,hy,rfl⟩,hle⟩ := backward_min (E := E) (hc.image l.continuous)
    ⟨_,hmem⟩ hab hp hsub _ hmem
  rw [hi] at hle
  exact ⟨y,hy,hle⟩

end TwoD.D
