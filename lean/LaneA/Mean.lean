import LaneA.HeatCP
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.A
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 160000


open Real

def meanCost (β : ℝ) : ℝ :=
  1 + (radius (1/2))⁻¹ * ∫ t, envelope (1/2) (1+rateExp β) t

theorem meanCost_pos (β : ℝ) : 0 < meanCost β := by
  have hn : 0 ≤ ∫ t, envelope (1/2) (1+rateExp β) t := integral_nonneg fun t => (exp_pos _).le
  have hr := radius_pos (by norm_num : (0:ℝ)<1/2)
  exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (inv_nonneg.mpr hr.le) hn)

theorem mean_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (β : ℝ) {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ t, ‖f t‖ ≤ exp ((1+rateExp β)*|t|) * M) :
    ‖(radius (1/2))⁻¹ • ∫ t, heat t • f t‖ ≤ meanCost β * M := by
  have hr := radius_pos (by norm_num : (0:ℝ)<1/2)
  have hi := (envelope_int (by norm_num : (0:ℝ)<1/2) (1+rateExp β)).mul_const M
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
  unfold meanCost
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left one_pos.le) hm)
  rw [mul_assoc,← integral_mul_const]
  refine mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hi ?_) (inv_nonneg.mpr hr.le)
  refine Eventually.of_forall fun t => ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (heat_pos _)]
  apply (mul_le_mul_of_nonneg_left (h t) (heat_pos t).le).trans
  rw [heat,envelope,Real.exp_add,mul_assoc]

def localMap (K A : Op ι) : Op ι →L[ℂ] EuclideanSpace ℂ (ι × ι) :=
  (liftK K).comp (LinearMap.toContinuousLinearMap {
    toFun := fun X => bracket A X
    map_add' := by intros; simp only [bracket,mul_add,add_mul];abel
    map_smul' := by intros; simp only [bracket,mul_smul_comm,smul_mul_assoc,← smul_sub,RingHom.id_apply]
  })

theorem turn_comm {H : Op ι} (hh : H.IsHermitian) (A X : Op ι) (t : ℝ) :
    bracket A (turn H t X) = turn H t (bracket (turn H (-t) A) X) := by
  simp only [bracket,turn_eq hh,move_sub,move_mul,← move_add,Complex.ofReal_neg,mul_neg,
    add_neg_cancel,move_zero]

theorem mean_local {b : Bounds} {β : ℝ} {h : Interaction d}
    {F : Tests d} {X : Alg d} {M : ℝ} (hm : 0 ≤ M)
    (he : BoundsAll b β (energy h) X F M) (x : S) (a : Labels d x) :
    let H := energy h
    ‖liftK (β • H) (bracket (letter F x a) (smooth H X))‖ ≤ meanCost β * M := by
  intro H
  let _ := config_ne d
  have hk := energy_hermitian h
  let A := letter F x a
  let K := β • H
  change ‖localMap K A (smooth H X)‖ ≤ _
  rw [through_heat hk]
  apply mean_bound _ _ hm
  intro t
  change ‖liftK K (bracket A (turn H t X))‖ ≤ _
  rw [turn_comm hk,liftK_turn hk β rfl]
  have h1 := he (-t) x a 1 1 (wing_one _ _) (wing_one _ _)
  rw [one_mul,mul_one,sizeAt,abs_neg,mul_comm M] at h1
  apply h1.trans
  have h2 : rateExp β ≤ 1+rateExp β := le_add_of_nonneg_left one_pos.le
  gcongr

theorem turn_lift_deriv {H : Op ι} (hh : H.IsHermitian) (K X : Op ι) (t : ℝ) :
    HasDerivAt (fun u => liftK K (turn H u X))
      (Complex.I • liftK K (turn H t (bracket H X))) t := by
  have he := (hasDerivAt_const t ((liftK K).restrictScalars ℝ)).clm_apply (turn_deriv hh X t)
  simpa using! he

theorem turn_distance {H : Op ι} (hh : H.IsHermitian) (β : ℝ) (X : Op ι) (t : ℝ) :
    let K := β • H
    ‖liftK K X - liftK K (turn H t X)‖ ≤ ‖liftK K (bracket H X)‖ * |t| := by
  intro K
  let f (u : ℝ) := liftK K (turn H u X)
  have he (u : ℝ) : ‖deriv f u‖ ≤ ‖liftK K (bracket H X)‖ := by
    rw [show deriv f u = _ from (turn_lift_deriv hh K X u).deriv,norm_smul,Complex.norm_I,
      one_mul,liftK_turn hh β rfl]
  have hl := Convex.norm_image_sub_le_of_norm_deriv_le
    (s := (Set.univ : Set ℝ)) (f := f) (fun u _ => (turn_lift_deriv hh K X u).differentiableAt)
    (fun u _ => he u) convex_univ (mem_univ t) (mem_univ 0)
  simpa only [f,turn_zero hh,zero_sub,norm_neg,Real.norm_eq_abs] using hl

theorem mean_error [Nonempty ι] {H : Op ι} (hh : H.IsHermitian) {β : ℝ} (hb : 0 < β)
    (X : Op ι) :
    let K := β • H
    ‖liftK K (X - smooth H X)‖ ≤ meanCost β * ‖liftK K (bracket H X)‖ := by
  intro K
  have hi := ((liftK K).restrictScalars ℝ).integrable_comp (heat_turn_int hh X)
  have hi' : Integrable (fun t => heat t • liftK K (turn H t X)) := by
    have he (t : ℝ) : ((liftK K).restrictScalars ℝ) (heat t • turn H t X) =
        heat t • liftK K (turn H t X) := map_smul ((liftK K).restrictScalars ℝ) _ _
    simp only [he] at hi
    exact hi
  rw [map_sub,through_heat hh,← heat_mean_const (liftK K X),← smul_sub,
    ← integral_sub (heat_int.smul_const _) hi']
  simp only [← smul_sub]
  apply mean_bound _ _ (norm_nonneg _)
  intro t
  apply (turn_distance hh β X t).trans
  rw [mul_comm]
  have hr := rateExp_pos hb
  have he : |t| ≤ exp ((1+rateExp β)*|t|) := by
    apply le_trans _ (Real.add_one_le_exp _)
    nlinarith [mul_nonneg hr.le (abs_nonneg t)]
  exact mul_le_mul_of_nonneg_right he (norm_nonneg _)

theorem score_loss [Nonempty ι] {H : Op ι} (hh : H.IsHermitian) (β : ℝ)
    (A B O : Op ι) (ho : HC O) :
    let W := G β H
    (trace (W*A*W*O)).re - (trace (W*B*W*O)).re ≤ ‖liftK (β • H) (A-B)‖ := by
  intro W
  let K := β • H
  have hk := scaled_herm hh β
  have he : trace (W*A*W*O) - trace (W*B*W*O) = kms (G 1 K) O (A-B) := by
    rw [kms,G_scale,ho.1.eq,← trace_sub,← sub_mul,← sub_mul,← mul_sub]
    unfold W
    simp only [mul_assoc]
    rw [← mul_assoc,trace_mul_comm (G β H * (A-B))]
    simp only [mul_assoc]
  rw [← Complex.sub_re,he,← liftK_pair hk]
  apply ((Complex.re_le_norm _).trans (trace_cs _ _)).trans
  rw [← vecHS_norm,← vecHS_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) ((liftK_le hk O).trans ho.2)

end TwoD.A

