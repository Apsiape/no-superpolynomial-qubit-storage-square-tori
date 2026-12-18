import LaneD.Cross
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Op ι}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 350000

theorem rot_constant {f : Op ι → ℂ} (hc : Continuous f) (X : Op ι)
    (h : ∀ t : ℝ, f (rotation H t X) = f X) (U : Rotations H) : f (rotMap U X) = f X := by
  refine closure_minimal (s := range (rotation H)) (t := {Q : SuperC ι | f (Q X) = f X})
    ?_ (isClosed_eq (hc.comp (continuous_id.clm_apply continuous_const)) continuous_const) U.property
  rintro _ ⟨t,rfl⟩
  exact h t

theorem rot_mean {μ : Measure (Rotations H)} (hμ : HaarLaw H μ)
    (f : Op ι → ℂ) (hc : Continuous f) (X : Op ι) (w v : ℝ)
    (h : ∀ (t : ℝ) (Y : Op ι), f (rotation H t Y) =
       Complex.exp (Complex.I*t*((w-v:ℝ):ℂ)) * f Y) :
    (∫ U, f (rotMap U X) ∂μ) = if w = v then f X else 0 := by
  have := hμ.1
  split
  · next he =>
    have ha := rot_constant (H := H) hc X (fun t => by rw [h,he]; simp)
    simp only [ha, integral_const, probReal_univ,one_smul]
  · next he =>
    let t := Real.pi/(w-v)
    have hm : Complex.exp (Complex.I*t*((w-v:ℝ):ℂ)) = -1 := by
      rw [mul_assoc,← Complex.ofReal_mul, show t * (w-v) = Real.pi from
        div_mul_cancel₀ _ (sub_ne_zero.mpr he),mul_comm,Complex.exp_pi_mul_I]
    let V : Rotations H := ⟨rotation H t,subset_closure (mem_range_self t)⟩
    obtain ⟨τ,hτ,hme,hmap⟩ := hμ.2 V
    let g := fun U : Rotations H => f (rotMap U X)
    have hg : Continuous g := hc.comp ((rot_cont H).clm_apply continuous_const)
    have heq (U : Rotations H) : g (τ U) = -g U := by
      unfold g
      rw [hτ]
      change f (rotation H t (rotMap U X)) = _
      rw [h,hm,neg_one_mul]
    have hi := integral_map_of_stronglyMeasurable (μ := μ) hme hg.stronglyMeasurable
    simp only [hmap,heq,integral_neg] at hi
    exact CharZero.neg_eq_self_iff.mp hi.symm

theorem cross_cont (hh : H.IsHermitian) (β : ℝ) (J K : Op ι) :
    Continuous (cross hh β J K) := by
  change Continuous (fun X : Op ι => -trace (G β H * Xᴴ * G β H * crossOp hh β J K X))
  have hc : Continuous (fun Y : Op ι => trace Y) := by
    have h' : Continuous (fun Y : Op ι => trace (Y * 1)) := (traceAt (1 : Op ι)).continuous
    simpa only [mul_one] using h'
  have hd : Continuous (fun X : Op ι => crossOp hh β J K X) := by
    change Continuous (fun X : Op ι => Complex.I • bracket
      ((Complex.I/2) • A.tanMap β H (Jᴴ * K)) X +
      (Jᴴ * X * K - (2 : ℂ)⁻¹ • (Jᴴ * K * X + X * (Jᴴ * K))))
    unfold bracket
    fun_prop
  exact (hc.comp (show Continuous (fun X : Op ι => G β H * Xᴴ * G β H * crossOp hh β J K X)
    from ((continuous_const.mul continuous_id.star).mul continuous_const).mul hd)).neg

theorem cross_avg (hh : H.IsHermitian) {μ : Measure (Rotations H)} (hμ : HaarLaw H μ)
    (β : ℝ) (Y X : Op ι) (w v : ℝ) :
    let f := cross hh β (component H w Y) (component H v Y)
    (∫ U, f (rotMap U X) ∂μ) = if w = v then f X else 0 := by
  intro f
  apply rot_mean hμ f (cross_cont hh β _ _)
  intro t Z
  have he (r : ℝ) : rotation H (-t) (component H r Y) =
      Complex.exp (Complex.I * (-t : ℝ) * r) • component H r Y := component_move hh _ _ _
  have hi : rotation H (-t) (rotation H t Z) = Z := by
    change (rotation H (-t) * rotation H t) Z = _
    rw [← rot_add,neg_add_cancel,rot_zero]
    rfl
  dsimp only [f]
  rw [← cross_move hh β _ _ (rotation H t Z) (-t),hi,he,he,cross_scale,
    Complex.star_def,← Complex.exp_conj,← Complex.exp_add]
  congr 2
  simp only [map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_neg,Complex.ofReal_sub]
  ring

end TwoD.D
