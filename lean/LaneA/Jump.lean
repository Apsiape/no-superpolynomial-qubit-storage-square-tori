import LaneA.Polar
import Mathlib.MeasureTheory.Function.L2Space
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.A
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000


theorem calc_add {H : Op ι} (hh : H.IsHermitian) (f : ℝ → ℂ) (X Y : Op ι) :
    adCalc H f (X+Y) = adCalc H f X + adCalc H f Y := by
  apply rotate_injective hh.eigenvectorUnitary
  ext i j
  rw [map_add,Matrix.add_apply,rotate_calc hh,rotate_calc hh,rotate_calc hh,map_add,Matrix.add_apply,mul_add]

theorem calc_smul {H : Op ι} (hh : H.IsHermitian) (f : ℝ → ℂ) (c : ℂ) (X : Op ι) :
    adCalc H f (c • X) = c • adCalc H f X := by
  apply rotate_injective hh.eigenvectorUnitary
  ext i j
  rw [map_smul,Matrix.smul_apply,rotate_calc hh,rotate_calc hh,map_smul,Matrix.smul_apply,
    smul_eq_mul,smul_eq_mul,mul_left_comm]

def calcLin {H : Op ι} (hh : H.IsHermitian) (f : ℝ → ℂ) : Op ι →ₗ[ℂ] Op ι where
  toFun := adCalc H f
  map_add' := calc_add hh f
  map_smul' := calc_smul hh f

theorem jump_expansion {H : Op ι} (hh : H.IsHermitian) (β : ℝ) (c : Convention) (A : Op ι) :
    ∃ (w : ι × ι → ℝ) (B : ι × ι → Op ι), ∀ z,
    jump c β z H A = ∑ i, multiplier β z (w i) c • B i := by
  let U := hh.eigenvectorUnitary
  let w (i : ι × ι) := hh.eigenvalues i.1 - hh.eigenvalues i.2
  let V (i : ι × ι) := single i.1 i.2 (rotate U A i.1 i.2)
  refine ⟨w,fun i => (rotate U).symm (V i),fun z => ?_⟩
  apply rotate_injective U
  rw [map_sum,Fintype.sum_prod_type]
  simp only [map_smul,StarAlgEquiv.apply_symm_apply]
  ext i j
  rw [jump,rotate_calc hh]
  simp [V,w,Matrix.sum_apply,single_apply,ite_and,U]

theorem jump_cont {H : Op ι} (hh : H.IsHermitian) (β : ℝ) (c : Convention) (A : Op ι) :
    Continuous (fun z => jump c β z H A) := by
  obtain ⟨w,B,h⟩ := jump_expansion hh β c A
  simp_rw [h]
  exact continuous_finsetSum _ fun i _ => (multiplier_cont β (w i) c).smul continuous_const

theorem jump_mem {H : Op ι} (hh : H.IsHermitian) {β : ℝ} (hb : 0 < β) (c : Convention)
    (A : Op ι) : MemLp (fun z => jump c β z H A) 2 (obsMeasure c) := by
  obtain ⟨w,B,h⟩ := jump_expansion hh β c A
  simp_rw [h]
  apply memLp_finsetSum
  intro i _
  apply (memLp_two_iff_integrable_sq_norm _).mpr
  simp only [norm_smul,mul_pow]
  exact (multiplier_L2 hb (w i) c).mul_const _
  exact ((multiplier_cont β (w i) c).smul (continuous_const (y := B i))).aestronglyMeasurable

theorem jump_int {H : Op ι} (hh : H.IsHermitian) {β : ℝ} (hb : 0 < β) (c : Convention)
    (A Y : Op ι) :
    let J (z : ℝ) := jump c β z H A
    Integrable (fun z => (J z)ᴴ * J z) (obsMeasure c) ∧
    Integrable (fun z => dissipator (J z) Y) (obsMeasure c) := by
  intro J
  have h : MemLp J 2 (obsMeasure c) := jump_mem hh hb c A
  have hi : Integrable (fun z => (J z)ᴴ * J z) (obsMeasure c) := h.star.integrable_mul h
  exact ⟨hi, ((h.star.mul_const Y).integrable_mul h).sub
    (((hi.mul_const Y).add (hi.const_mul Y)).smul (2:ℂ)⁻¹)⟩

theorem reflect_int {E : Type} [NormedAddCommGroup E] (β : ℝ) {c : Convention}
    {f : ℝ → E} (hi : Integrable f (obsMeasure c)) :
    Integrable (fun z => f (reflectFreq β c z)) (obsMeasure c) := by
  cases c with
  | linewidth => exact hi
  | frequency s hs d hd p =>
    change Integrable _ volume at hi
    exact hi.comp_sub_left _


def coherent {H : Op ι} (hh : H.IsHermitian) (β : ℝ) (Y : Op ι) : Op ι →L[ℂ] Op ι :=
  LinearMap.toContinuousLinearMap {
    toFun := fun M => Complex.I • bracket ((Complex.I / 2) • tanMap β H M) Y
    map_add' := by
      intro A B
      simp only [tanMap,calc_add hh,bracket,smul_add,add_mul,mul_add,smul_sub]; abel
    map_smul' := by
      intro c A
      simp only [tanMap,calc_smul hh,bracket,smul_mul_assoc,mul_smul_comm,
        ← smul_sub,smul_smul,RingHom.id_apply]; ring_nf
  }

def negativeTest (W X : Op ι) : Op ι →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun Y => -kms W X Y
    map_add' := by intros; simp only [kms,mul_add,trace_add,neg_add]
    map_smul' := by intros; simp only [kms,mul_smul_comm,trace_smul,smul_neg,RingHom.id_apply]
  }

theorem coherent_eq {H : Op ι} (hh : H.IsHermitian) (β : ℝ) (Y J : Op ι) :
    coherent hh β Y (Jᴴ*J) + dissipator J Y =
      Jᴴ*Y*J - (lossL β H (Jᴴ*J)*Y + Y*lossR β H (Jᴴ*J)) := by
  change Complex.I • bracket ((Complex.I / 2) • tanMap β H (Jᴴ*J)) Y + _ = _
  simp only [bracket,dissipator,lossL,lossR,smul_mul_assoc,mul_smul_comm,smul_sub,smul_add,
    smul_smul,show Complex.I * (Complex.I / 2) = -(2:ℂ)⁻¹ by
      rw [div_eq_mul_inv,← mul_assoc,Complex.I_mul_I,neg_one_mul],neg_smul,add_mul,mul_sub]
  abel

theorem paired_eq {H : Op ι} (hh : H.IsHermitian) (β : ℝ) (J X Y : Op ι) :
    pairedMode β H J X Y 0 =
    negativeTest (G β H) X (coherent hh β Y (Jᴴ*J) + dissipator J Y) := by
  rw [coherent_eq]
  change _ = -trace (G β H * Xᴴ * G β H * _)
  rw [mul_assoc (G β H), mul_assoc (G β H),trace_mul_comm (G β H)]
  simp only [pairedMode,matrixMode,move_zero,weightedLoss]
  conv_lhs => enter [1,2,1,2,2]; rw [loss_balance hh]
  simp only [mul_assoc,sub_mul,add_mul,mul_sub,mul_add,trace_sub,trace_add]
  abel


theorem single_test {H : Op ι} (hh : H.IsHermitian) {β : ℝ} (hb : 0 < β) (c : Convention)
    (A X Y : Op ι) :
    let J (z : ℝ) := jump c β z H A
    let P (z : ℝ) := pairedMode β H (J z) X Y 0
    Integrable P (obsMeasure c) ∧
    (∫ z, P z ∂obsMeasure c) =
      negativeTest (G β H) X (coherent hh β Y (average c (fun z => (J z)ᴴ * J z)) +
        average c (fun z => dissipator (J z) Y)) := by
  intro J P
  obtain ⟨hi,hj⟩ := jump_int hh hb c A Y
  have hk := (coherent hh β Y).integrable_comp hi
  unfold P J
  simp_rw [paired_eq hh]
  refine ⟨(negativeTest _ _).integrable_comp (hk.add hj),?_⟩
  rw [average_eq,average_eq,← (coherent hh β Y).integral_comp_comm hi,
    ← integral_add hk hj]
  exact (negativeTest (G β H) X).integral_comp_comm (hk.add hj)

theorem ref_test (c : Convention) (β : ℝ) (H : Alg d) (l : Letters d)
    (X Y : Alg d) (hb : 0 < β) (hh : H.IsHermitian) :
    -kms (G β H) X (refGen c β H l Y) =
    ∑ x, ∑ j, ∫ z, pairedMode β H (jump c β z H (site d x (l.A x j))) X Y 0 ∂obsMeasure c := by
  change negativeTest (G β H) X (coherent hh β Y (jumpSum c β H l (fun J => Jᴴ * J)) +
    jumpSum c β H l (fun J => dissipator J Y)) = _
  simp only [jumpSum,map_sum,map_add,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
  rw [(single_test hh hb c (site d x (l.A x j)) X Y).2,map_add]
  rfl

theorem pair_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (β : ℝ) {c : Convention}
    {f g : ℝ → E} (hi : Integrable f (obsMeasure c)) (hj : Integrable g (obsMeasure c))
    (h : ∀ z, f z + f (reflectFreq β c z) = g z + g (reflectFreq β c z)) :
    (∫ z, f z ∂obsMeasure c) = ∫ z, g z ∂obsMeasure c := by
  have he := congrArg (fun F : ℝ → E => ∫ z, F z ∂obsMeasure c) (funext h)
  rw [integral_add hi (reflect_int β hi),integral_add hj (reflect_int β hj),
    reflect_integral,reflect_integral,← two_smul ℝ,← two_smul ℝ] at he
  exact smul_right_injective _ (by norm_num : (2:ℝ) ≠ 0) he

theorem single_conj {H A : Op ι} (hh : H.IsHermitian) (ha : A.IsHermitian)
    {β : ℝ} (hb : 0 < β) (c : Convention) (X Y : Op ι) :
    (∫ z, pairedMode β H (jump c β z H A) X Y 0 ∂obsMeasure c) =
      star (∫ z, pairedMode β H (jump c β z H A) Y X 0 ∂obsMeasure c) := by
  rw [Complex.star_def,← integral_conj]
  apply pair_congr β (single_test hh hb c A X Y).1
  · exact Complex.conjCLE.toContinuousLinearMap.integrable_comp (single_test hh hb c A Y X).1
  intro z
  rw [← map_add,← (pIntegral_pair hh ha hb c z X Y),← (pIntegral_pair hh ha hb c z Y X),
    map_add,← Complex.star_def,pIntegral_conj hh,pIntegral_conj hh]

theorem ref_unital (c : Convention) (β : ℝ) (H : Alg d) (l : Letters d) :
    refGen c β H l 1 = 0 := by
  have h (J : Alg d) : dissipator J 1 = 0 := by
    rw [dissipator,mul_one,mul_one,one_mul,← two_smul ℂ,
      inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0),sub_self]
  simp only [refGen,bracket,mul_one,one_mul,sub_self,smul_zero,zero_add,jumpSum,h,average_eq,
    integral_zero,Finset.sum_const_zero]

theorem reference (c : Convention) (β : ℝ) (H : Alg d) (l : Letters d)
    (hb : 0 < β) (hh : H.IsHermitian) :
    refGen c β H l 1 = 0 ∧ SymmetricKMS (G β H) (refGen c β H l) ∧
      ∀ X, trace (gibbs β H * refGen c β H l X) = 0 := by
  let _ := config_ne d
  have hs : SymmetricKMS (G β H) (refGen c β H l) := by
    intro X Y
    apply neg_injective
    rw [← kms_conj (G_pd hh β).isHermitian Y,← star_neg,ref_test _ _ _ _ _ _ hb hh,
      ref_test _ _ _ _ _ _ hb hh,star_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [star_sum]
    exact Finset.sum_congr rfl fun j _ => single_conj hh (site_hermitian _ _ (l.herm x j)) hb c X Y
  refine ⟨ref_unital ..,hs,fun X => ?_⟩
  simpa [kms,ref_unital,G_sq hh] using hs 1 X

end TwoD.A
