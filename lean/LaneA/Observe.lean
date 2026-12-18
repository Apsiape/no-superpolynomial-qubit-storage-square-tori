import LaneA.Jump
import LaneA.Budget
import Mathlib.MeasureTheory.Integral.Prod
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.A
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000


theorem kms_fact (A X : Op ι) :
    (kms (Aᴴ*A) X X).re = hsSq (A*X*Aᴴ) := by
  rw [kms,hsSq,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,← mul_assoc _ _ Aᴴ,
    trace_mul_comm _ Aᴴ]
  simp only [mul_assoc]

theorem kms_pos {W : Op ι} (hw : W.PosSemidef) (X : Op ι) :
    0 ≤ (kms W X X).re := by
  obtain ⟨A,hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hw.nonneg
  rw [hA,star_eq_conjTranspose,kms_fact]
  exact hsSq_nonneg _

theorem kms_sq {W : Op ι} (hw : W.PosSemidef) (X : Op ι) :
    kmsNorm W X ^ 2 = (kms W X X).re := Real.sq_sqrt (kms_pos hw X)

theorem kernel_pos {β : ℝ} (hb : 0 < β) (t : ℝ) : 0 < kernel β t :=
  inv_pos.mpr (mul_pos hb (Real.cosh_pos _))

theorem kernel_cont {β : ℝ} (hb : 0 < β) : Continuous (kernel β) := by
  have hp (t : ℝ) : β * Real.cosh (2*Real.pi*t/β) ≠ 0 :=
    mul_ne_zero hb.ne' (Real.cosh_pos _).ne'
  unfold kernel
  fun_prop

theorem obs_data [Nonempty ι] {H : Op ι} (hh : H.IsHermitian) {β : ℝ} (hb : 0 < β)
    (J X : Op ι) :
    Integrable (fun t : ℝ => kernel β t *
      kmsNorm (G β H) (bracket (turn H t (tilt β H J)) X)^2) ∧
    observed β H J X = (pIntegral β H J X X).re := by
  have hi := polar_int hh hb (G β H) X X (tilt β H J)
  unfold observed pIntegral
  have hi' : Integrable (fun t : ℝ =>
      ((kernel β t : ℂ) * polarTerm (G β H) X X (turn H t (tilt β H J))).re) := hi.re
  have he : (∫ t : ℝ,
      ((kernel β t : ℂ) * polarTerm (G β H) X X (turn H t (tilt β H J))).re) =
      (pIntegral β H J X X).re := integral_re hi
  simp only [Complex.re_ofReal_mul,polarTerm] at hi' he
  simp only [kms_sq (G_pd hh β).posSemidef]
  exact ⟨hi',he⟩

theorem obs_nn {β : ℝ} (hb : 0 < β) (H J X : Op ι) : 0 ≤ observed β H J X :=
  integral_nonneg fun _ => mul_nonneg (kernel_pos hb _).le (sq_nonneg _)

theorem turn_cont {H : Op ι} (hh : H.IsHermitian) {E : Type} [TopologicalSpace E]
    {t : E → ℝ} {A : E → Op ι} (ht : Continuous t) (ha : Continuous A) :
    Continuous fun p => turn H (t p) (A p) := by
  have hc := (ce_diff H).continuous
  simp only [turn_eq hh,move]
  fun_prop

theorem kms_cont (W : Op ι) : Continuous (kmsNorm W) := by
  unfold kmsNorm kms
  exact (Complex.continuous_re.comp (continuous_trace.comp (by fun_prop))).sqrt

theorem obs_meas {H : Op ι} (hh : H.IsHermitian) {β : ℝ} (hb : 0 < β) (c : Convention)
    (A X : Op ι) : StronglyMeasurable (fun z => observed β H (jump c β z H A) X) := by
  have hc := (jump_cont hh β c A).comp (continuous_fst (X := ℝ) (Y := ℝ))
  have hd : Continuous (fun p : ℝ × ℝ => tilt β H (jump c β p.1 H A)) := by
    unfold tilt kick
    exact (continuous_const.mul hc).mul continuous_const
  have ht := turn_cont hh continuous_snd hd
  have he := (kms_cont (G β H)).comp ((ht.mul (continuous_const (y := X))).sub
    ((continuous_const (y := X)).mul ht))
  exact (((kernel_cont hb).comp continuous_snd).mul (he.pow 2)).stronglyMeasurable.integral_prod_right'

theorem obs_single [Nonempty ι] {H A : Op ι} (hh : H.IsHermitian) (ha : A.IsHermitian)
    {β : ℝ} (hb : 0 < β) (c : Convention) (X : Op ι) :
    let J (z : ℝ) := jump c β z H A
    Integrable (fun z => observed β H (J z) X) (obsMeasure c) ∧
      realAvg c (fun z => observed β H (J z) X) =
        (∫ z, pairedMode β H (J z) X X 0 ∂obsMeasure c).re := by
  intro J
  let f (z : ℝ) := observed β H (J z) X
  let g (z : ℝ) := (pairedMode β H (J z) X X 0).re
  have hg : Integrable g (obsMeasure c) := (single_test hh hb c A X X).1.re
  have he (z : ℝ) : f z + f (reflectFreq β c z) = g z + g (reflectFreq β c z) := by
    unfold f g J
    rw [(obs_data hh hb _ _).2,(obs_data hh hb _ _).2,← Complex.add_re,← Complex.add_re,
      pIntegral_pair hh ha hb]
  have hf : Integrable f (obsMeasure c) := by
    apply (hg.add (reflect_int β hg)).mono' (obs_meas hh hb c A X).aestronglyMeasurable
    refine Eventually.of_forall fun z => ?_
    change ‖f z‖ ≤ g z + g _
    rw [← he,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f z from obs_nn hb _ _ _)]
    exact le_add_of_nonneg_right (obs_nn hb _ _ _)
  refine ⟨hf,?_⟩
  rw [realAvg_eq,pair_congr β hf hg he]
  exact integral_re (single_test hh hb c A X X).1

theorem polarize (c : Convention) (β : ℝ) (H : Alg d) (l : Letters d) (X : Alg d)
    (hb : 0 < β) (hh : H.IsHermitian) : D c β H l X = obsForm c β H l X := by
  let _ := config_ne d
  rw [D,← Complex.neg_re,ref_test _ _ _ _ _ _ hb hh,obsForm]
  simp only [Complex.re_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ =>
    (obs_single hh (site_hermitian _ _ (l.herm x j)) hb c X).2.symm

theorem D_nn (c : Convention) (β : ℝ) (H : Alg d) (l : Letters d) (X : Alg d)
    (hb : 0 < β) (hh : H.IsHermitian) : 0 ≤ D c β H l X := by
  rw [polarize _ _ _ _ _ hb hh,obsForm]
  simp only [realAvg_eq]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => obs_nn hb _ _ _

end TwoD.A

