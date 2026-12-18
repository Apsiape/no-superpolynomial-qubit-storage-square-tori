import LaneD.Positive
import LaneD.Budget
import LaneB.Trace
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

open TwoD.B

def relEnt (ρ τ : Op ι) : ℝ := mass (ρ * (CFC.log ρ - CFC.log τ))

theorem log_herm (X : Op ι) : (CFC.log X).IsHermitian :=
  IsSelfAdjoint.log

theorem exp_diag {X : Op ι} (hx : X.PosDef) :
    rotate (log_herm X).eigenvectorUnitary X =
      realDiag (fun i => Real.exp ((log_herm X).eigenvalues i)) := by
  have h := rotate_boltz (log_herm X) (-1)
  simpa only [boltz,neg_neg,one_smul,one_mul,CFC.exp_log X hx.isStrictlyPositive] using h

theorem mixed_mass (U V : Matrix.unitaryGroup ι ℂ) (X Y : Op ι) (x y : ι → ℝ)
    (hx : rotate U X = realDiag x) (hy : rotate V Y = realDiag y) :
    mass (X*Y) = ∑ i, ∑ j, x i * y j * ‖((U : Op ι)ᴴ * (V : Op ι)) i j‖^2 := by
  let R : Op ι := (U : Op ι)ᴴ * (V : Op ι)
  have hr : rotate U Y = R * realDiag y * Rᴴ := by
    rw [← hy, rotate,rotate,Unitary.conjStarAlgAut_star_apply,
      Unitary.conjStarAlgAut_star_apply]
    have hv : (V : Op ι) * (V : Op ι)ᴴ = 1 := V.property.2
    simp only [R,star_eq_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,mul_assoc]
    rw [← mul_assoc (V : Op ι) (V : Op ι)ᴴ,hv,one_mul,
      ← mul_assoc (V : Op ι) (V : Op ι)ᴴ,hv,one_mul]
  rw [← rotate_mass U, map_mul, hx, hr]
  simp only [mass,trace,diag_apply,realDiag,diagonal_mul,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply,Finset.mul_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_diagonal,conjTranspose_apply]
  change (((x i : ℂ) * (R i j * y j * star (R i j)))).re = x i * y j * ‖R i j‖^2
  rw [show (x i : ℂ) * (R i j * y j * star (R i j)) =
    x i * y j * (R i j * star (R i j)) by ring,Complex.star_def,Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  rw [← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_re]

theorem diag_one (U : Matrix.unitaryGroup ι ℂ) :
    rotate U 1 = realDiag (fun _ => 1) := by
  simp [realDiag]

theorem klein {X Y : Op ι} (hx : X.PosDef) (hy : Y.PosDef) :
    mass X - mass Y ≤ relEnt X Y := by
  let U := (log_herm X).eigenvectorUnitary
  let V := (log_herm Y).eigenvectorUnitary
  let x := (log_herm X).eigenvalues
  let y := (log_herm Y).eigenvalues
  have hxl : rotate U (X * CFC.log X) = realDiag (fun i => Real.exp (x i) * x i) := by
    rw [map_mul,exp_diag hx,rotate_diag (log_herm X)]
    simp [realDiag,diagonal_mul_diagonal,x]
  have a := mixed_mass U V _ _ _ _ (exp_diag hx) (diag_one V)
  have b := mixed_mass U V _ _ _ _ (diag_one U) (exp_diag hy)
  have c := mixed_mass U V _ _ _ _ hxl (diag_one V)
  have d := mixed_mass U V _ _ _ _ (exp_diag hx) (rotate_diag (log_herm Y))
  simp only [one_mul,mul_one] at a b c
  rw [a,b,relEnt,mul_sub,show ∀ A B : Op ι, mass (A-B) = mass A - mass B by
    intros; simp only [mass,trace_sub,Complex.sub_re],c,d]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [← sub_mul,← sub_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  change Real.exp (x i) - Real.exp (y j) ≤
    Real.exp (x i) * x i - Real.exp (x i) * y j
  have h := Real.add_one_le_exp (y j - x i)
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at h
  linarith

theorem relEnt_nn {X Y : Op ι} (hx : X.PosDef) (hy : Y.PosDef) (ht : trace X = trace Y) :
    0 ≤ relEnt X Y := by
  simpa only [mass,ht,sub_self] using klein hx hy

/-- At fixed trace, relative entropy is a supremum of trace tests. -/
theorem supporting_trace {X Y : Op ι} (hx : X.PosDef) (hy : Y.PosDef) (ht : trace X = trace Y)
    (τ : Op ι) : mass (X * (CFC.log Y - CFC.log τ)) ≤ relEnt X τ := by
  have h := relEnt_nn hx hy ht
  simp only [relEnt,mass,mul_sub,trace_sub,Complex.sub_re] at h ⊢
  linarith

theorem entropy_ac {a b : ℝ} {ρ : ℝ → Op ι}
    (hac : AbsolutelyContinuousOnInterval ρ a b)
    (hp : ∀ t ∈ uIcc a b, (ρ t).PosDef) (ht : ∀ t ∈ uIcc a b, trace (ρ t) = 1)
    (τ : Op ι) : AbsolutelyContinuousOnInterval (fun t => relEnt (ρ t) τ) a b := by
  have hc : ContinuousOn (fun t => CFC.log (ρ t) - CFC.log τ) (uIcc a b) :=
    (CFC.continuousOn_log.comp hac.continuousOn
      (fun t h => ⟨(hp t h).isHermitian,(hp t h).isUnit⟩)).sub continuousOn_const
  obtain ⟨B,hB⟩ := isCompact_uIcc.exists_bound_of_continuousOn hc
  let l : Op ι →L[ℝ] ℂ := traceAt 1
  let C := ‖l‖ * |B|
  let f := fun X => relEnt X τ
  let K := ρ '' uIcc a b
  have hle (X : Op ι) (hx : X ∈ K) (Y : Op ι) (hy : Y ∈ K) : f X - f Y ≤ C * ‖X-Y‖ := by
    obtain ⟨t,h,rfl⟩ := hx
    obtain ⟨s,k,rfl⟩ := hy
    let Z := CFC.log (ρ t) - CFC.log τ
    have H := supporting_trace (hp s k) (hp t h) ((ht s k).trans (ht t h).symm) τ
    calc
      _ ≤ mass (ρ t * Z) - mass (ρ s * Z) := sub_le_sub le_rfl H
      _ = (l ((ρ t - ρ s)*Z)).re := by
        change _ = (trace (((ρ t - ρ s)*Z)*1)).re
        rw [mul_one,sub_mul,trace_sub,Complex.sub_re]; rfl
      _ ≤ ‖l ((ρ t - ρ s)*Z)‖ := Complex.re_le_norm _
      _ ≤ ‖l‖ * ‖(ρ t - ρ s)*Z‖ := l.le_opNorm _
      _ ≤ ‖l‖ * (‖ρ t - ρ s‖ * |B|) := by
        exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left ((hB t h).trans (le_abs_self B)) (norm_nonneg _)))
          (norm_nonneg _)
      _ = _ := by unfold C; ring
  have hl : LipschitzOnWith ⟨C,by unfold C; positivity⟩ f K := by
    apply LipschitzOnWith.of_dist_le_mul
    intro X h Y k
    rw [Real.dist_eq,dist_eq_norm]
    exact abs_sub_le_iff.mpr ⟨hle X h Y k,by rw [norm_sub_rev]; exact hle Y k X h⟩
  exact hl.comp_absolutelyContinuousOnInterval (fun t h => ⟨t,h,rfl⟩) hac

/-- Differentiating the supporting trace at a contact point suffices. -/
theorem entropy_deriv {ρ : ℝ → Op ι} {a b t d : ℝ} {v τ : Op ι}
    (hm : t ∈ Ioo a b)
    (hp : ∀ s ∈ Icc a b, (ρ s).PosDef) (ht : ∀ s ∈ Icc a b, trace (ρ s) = 1)
    (hd : HasDerivAt ρ v t) (hf : HasDerivAt (fun s => relEnt (ρ s) τ) d t) :
    d = mass (v * (CFC.log (ρ t) - CFC.log τ)) := by
  let l := Complex.reCLM.comp (traceAt (CFC.log (ρ t) - CFC.log τ))
  have hl := apply_derivative l hd
  have hmin : IsLocalMin (fun s => relEnt (ρ s) τ - l (ρ s)) t := by
    have hmt : t ∈ Icc a b := Ioo_subset_Icc_self hm
    filter_upwards [Icc_mem_nhds hm.1 hm.2] with s hs
    change l (ρ t) - l (ρ t) ≤ relEnt (ρ s) τ - l (ρ s)
    rw [sub_self,sub_nonneg]
    exact supporting_trace (hp s hs) (hp t hmt) ((ht s hs).trans (ht t hmt).symm) τ
  exact sub_eq_zero.mp (hmin.hasDerivAt_eq_zero (hf.sub hl))

end TwoD.D
