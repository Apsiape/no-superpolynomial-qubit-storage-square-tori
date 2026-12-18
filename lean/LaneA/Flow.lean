import Foundation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Star
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.A
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

/-- Concatenation across finitely many exceptional times, including breaks at endpoints. -/
theorem pieces (bad : Finset ℝ) (P : ℝ → ℝ → Prop)
    (join : ∀ a b c, a ≤ b → b ≤ c → P a b → P b c → P a c)
    {a b : ℝ} (hab : a ≤ b)
    (localStep : ∀ u v, a ≤ u → u ≤ v → v ≤ b →
      (∀ t ∈ Ioo u v, t ∉ bad) → P u v) : P a b := by
  induction bad using Finset.induction_on generalizing a b with
  | empty => exact localStep a b le_rfl hab le_rfl (by simp)
  | @insert x s _ ih =>
    by_cases hx : x ∈ Ioo a b
    · refine join a x b hx.1.le hx.2.le (ih hx.1.le ?_) (ih hx.2.le ?_)
      · intro u v ha hu hv h
        exact localStep u v ha hu (hv.trans hx.2.le) fun t ht =>
          by simp [(ht.2.trans_le hv).ne, h t ht]
      · intro u v ha hu hv h
        exact localStep u v (hx.1.le.trans ha) hu hv fun t ht =>
          by simp [(ha.trans_lt ht.1).ne', h t ht]
    · refine ih hab fun u v ha hu hv h => localStep u v ha hu hv fun t ht => ?_
      have hn : t ≠ x := fun e => hx (e ▸ show t ∈ Ioo a b from ⟨ha.trans_lt ht.1,ht.2.trans_le hv⟩)
      simp [hn,h t ht]

theorem mono_pieces {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (bad : Finset ℝ)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, t ∉ bad → ∃ z, HasDerivAt f z t ∧ 0 ≤ z) : f a ≤ f b := by
  refine pieces bad (fun x y => f x ≤ f y) (fun _ _ _ _ _ => le_trans) hab ?_
  intro u v hu huv hv reg
  have h (t : ℝ) (ht : t ∈ interior (Icc u v)) : ∃ z, HasDerivAt f z t ∧ 0 ≤ z := by
    rw [interior_Icc] at ht
    exact hd t ⟨hu.trans_lt ht.1, ht.2.trans_le hv⟩ (reg t ht)
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc u v) (hc.mono (Icc_subset_Icc hu hv))
    (fun t ht => (h t ht).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun t ht => (h t ht).choose_spec.1.deriv.symm ▸ (h t ht).choose_spec.2)
  exact hm (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv) huv

def unvec : EuclideanSpace ℂ (ι × ι) →L[ℂ] Op ι := LinearMap.toContinuousLinearMap
  { toFun := fun x => Matrix.of fun i j => x (i,j)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

theorem hs_op_aux (A : Op ι) : ‖A‖ ≤ ‖unvec (ι := ι)‖ * hs A := by
  rw [← vecHS_norm]
  exact unvec.le_opNorm (vecHS A)

theorem trace_sep (A B : Op ι) (h : ∀ X, trace (A*X) = trace (B*X)) : A = B := by
  ext i j
  simpa [trace_mul_single] using h (single j i 1)

theorem trace_deriv {f : ℝ → Op ι} {v : Op ι} {t : ℝ} (h : HasDerivAt f v t) (X : Op ι) :
    HasDerivAt (fun u => trace (f u * X)) (trace (v * X)) t := by
  have hu := (hasDerivAt_const t (traceAt X)).clm_apply h
  simp only [_root_.zero_apply, zero_add] at hu
  exact hu

theorem trace_deriv_strong {f : ℝ → Op ι} {t : ℝ} {g : Op ι → ℂ}
    (h : ∀ X, HasDerivAt (fun u => trace (f u * X)) (g X) t) :
    ∃ v, HasDerivAt f v t ∧ ∀ X, trace (v*X) = g X := by
  let v : Op ι := Matrix.of fun i j => g (single j i 1)
  have hf (i j : ι) : HasDerivAt (fun u => f u i j) (v i j) t := by
    simpa [trace_mul_single,v] using h (single j i 1)
  have he (X : Op ι) : (∑ i, ∑ j, X i j • single i j (1:ℂ)) = X := by
    ext; simp [Matrix.sum_apply,single_apply,ite_and]
  have hd : HasDerivAt f v t := by
    have H := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        (hf i j).smul_const (single i j (1:ℂ))
    simpa only [he] using H
  exact ⟨v,hd,fun X => (trace_deriv hd X).unique (h X)⟩

theorem real_deriv {f : ℝ → ℂ} {v : ℂ} {t : ℝ} (h : HasDerivAt f v t) :
    HasDerivAt (fun u => (f u).re) v.re t := by
  have hu := (hasDerivAt_const t Complex.reCLM).clm_apply h
  simp only [_root_.zero_apply, zero_add] at hu
  exact hu

theorem hs_deriv {f : ℝ → Op ι} {v : Op ι} {t : ℝ} (h : HasDerivAt f v t) :
    HasDerivAt (fun u => hsSq (f u)) (2 * (trace (v * (f t)ᴴ)).re) t := by
  have H := real_deriv (trace_deriv (h.star.fun_mul h) 1)
  simp only [star_eq_conjTranspose, mul_one, trace_add, Complex.add_re] at H
  have he : (trace (vᴴ * f t)).re = (trace ((f t)ᴴ * v)).re := by
    rw [← show ((f t)ᴴ * v)ᴴ = vᴴ * f t by simp, trace_conjTranspose]
    rfl
  rw [he, ← two_mul, trace_mul_comm] at H
  exact H

theorem hs_cont : Continuous (hsSq (ι := ι)) := by
  simp_rw [show @hsSq ι _ = fun A => ‖vecHS A‖^2 by funext A; rw [vecHS_norm,hs_sq]]
  fun_prop

theorem weak_gronwall (B : ℝ) (hb : 0 ≤ B) (L : Op ι → Op ι)
    (bound : ∀ X, ‖L X‖ ≤ B * ‖X‖) (A : Op ι) :
    |2 * (trace (A * L Aᴴ)).re| ≤
      (2 * ‖vecHS (ι := ι)‖ * B * ‖unvec (ι := ι)‖) * hsSq A := by
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hc := trace_cs Aᴴ (L Aᴴ)
  rw [conjTranspose_conjTranspose, hs_adj] at hc
  calc
    _ ≤ 2 * (hs A * hs (L Aᴴ)) := by gcongr; exact (Complex.abs_re_le_norm _).trans hc
    _ ≤ 2 * (hs A * (‖vecHS (ι := ι)‖ * (B * (‖unvec (ι := ι)‖ * hs A)))) := by
      have ha := hs_nn A
      have h1 := vecHS.le_opNorm (L Aᴴ)
      rw [vecHS_norm] at h1
      have h2 := bound Aᴴ
      rw [Matrix.l2_opNorm_conjTranspose] at h2
      gcongr
      exact h1.trans (mul_le_mul_of_nonneg_left
        (h2.trans (mul_le_mul_of_nonneg_left (hs_op_aux _) hb)) (norm_nonneg _))
    _ = _ := by rw [← hs_sq]; ring


theorem both_bounds {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (bad : Finset ℝ)
    (hc : ContinuousOn f (Icc a b)) (C : ℝ)
    (hd : ∀ t ∈ Ioo a b, t ∉ bad → ∃ z, HasDerivAt f z t ∧ |z| ≤ C * f t) :
    (f a = 0 ↔ f b = 0) := by
  have h1 : Real.exp (C*a) * f a ≤ Real.exp (C*b) * f b := by
    apply mono_pieces (f := fun x => Real.exp (C*x) * f x) hab bad (by fun_prop)
    intro t ht h
    obtain ⟨z,hz,hb⟩ := hd t ht h
    refine ⟨_, (((hasDerivAt_id' t).const_mul C).exp).fun_mul hz, ?_⟩
    simp only [mul_one]
    rw [mul_assoc, ← mul_add]
    exact mul_nonneg (Real.exp_pos _).le (by linarith [(abs_le.mp hb).1])
  have h2 : -(Real.exp (-C*a) * f a) ≤ -(Real.exp (-C*b) * f b) := by
    apply mono_pieces (f := fun x => -(Real.exp (-C*x) * f x)) hab bad (by fun_prop)
    intro t ht h
    obtain ⟨z,hz,hb⟩ := hd t ht h
    refine ⟨_, ((((hasDerivAt_id' t).const_mul (-C)).exp).fun_mul hz).neg, ?_⟩
    simp only [mul_one]
    rw [mul_assoc, ← mul_add]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (by linarith [(abs_le.mp hb).2]))
  constructor
  · intro h
    rw [h,mul_zero] at h1 h2
    exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith : Real.exp (-C*b)*f b ≤ 0)
      (Real.exp_pos _)) (nonneg_of_mul_nonneg_right h1 (Real.exp_pos _))
  · intro h
    rw [h,mul_zero] at h1 h2
    exact le_antisymm (nonpos_of_mul_nonpos_right h1 (Real.exp_pos _))
      (nonneg_of_mul_nonneg_right (by linarith : 0 ≤ Real.exp (-C*a)*f a) (Real.exp_pos _))

theorem hsSq_zero (A : Op ι) : hsSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have h' := hs_op_aux A
    simp [hs,h] at h'
    exact h'
  · rintro rfl
    simp [hsSq]

def WeakSol (L : Path ι) (f : ℝ → Op ι) : Prop :=
  ContinuousOn f (Ici 0) ∧ ∀ b : ℝ, 0 < b → ∃ bad : Finset ℝ, ∀ t ∈ Ioo 0 b, t ∉ bad →
    ∀ X, HasDerivAt (fun u => trace (f u * X)) (trace (f t * L t X)) t

theorem trajectory {L T : Path ι} (h : Evolution L T) (ρ : Op ι) :
    WeakSol L (fun u => T u ρ) := by
  refine ⟨h.2.1 ρ, fun b hb => ?_⟩
  obtain ⟨bad,hd⟩ := h.2.2.2 b hb
  exact ⟨bad,fun t ht h' => (hd t ht h').2 ρ⟩

theorem weak_zero {L T : Path ι} (h : Evolution L T)
    {f : ℝ → Op ι} (hf : WeakSol L f) {b : ℝ} (hb : 0 ≤ b) : f 0 = 0 ↔ f b = 0 := by
  rcases hb.eq_or_lt with he|hb
  · rw [he]
  obtain ⟨bad,hd⟩ := hf.2 b hb
  obtain ⟨B,hB⟩ := h.2.2.1
  rw [← hsSq_zero, ← hsSq_zero]
  refine both_bounds (f := fun t => hsSq (f t)) hb.le bad
    (hs_cont.comp_continuousOn (hf.1.mono Icc_subset_Ici_self))
    (2 * ‖vecHS (ι := ι)‖ * |B| * ‖unvec (ι := ι)‖) ?_
  intro t ht h'
  obtain ⟨v,hv,he⟩ := trace_deriv_strong (hd t ht h')
  refine ⟨_,hs_deriv hv,?_⟩
  rw [he]
  exact weak_gronwall _ (abs_nonneg B) (L t)
    (fun X => (hB t ht.1.le X).trans (by gcongr; exact le_abs_self _)) _

theorem weak_sub {L : Path ι} {f g : ℝ → Op ι} (hf : WeakSol L f) (hg : WeakSol L g) :
    WeakSol L (fun u => f u - g u) := by
  refine ⟨hf.1.sub hg.1, fun b hb => ?_⟩
  obtain ⟨s,hs⟩ := hf.2 b hb
  obtain ⟨r,hr⟩ := hg.2 b hb
  refine ⟨s ∪ r,fun t ht h X => ?_⟩
  simp only [Finset.mem_union,not_or] at h
  simpa only [sub_mul, trace_sub] using (hs t ht h.1 X).fun_sub (hr t ht h.2 X)

theorem weak_eq {L T : Path ι} (h : Evolution L T) {f g : ℝ → Op ι}
    (hf : WeakSol L f) (hg : WeakSol L g) {b : ℝ} (hb : 0 ≤ b) :
    f 0 = g 0 ↔ f b = g b := by
  simpa only [sub_eq_zero] using weak_zero h (weak_sub hf hg) hb

theorem flow (L T U : Path ι) (h : Evolution L T) (k : Evolution L U) (t : ℝ)
    (ht : 0 ≤ t) : T t = U t := by
  funext ρ
  exact (weak_eq h (trajectory h ρ) (trajectory k ρ) ht).mp (by rw [h.1,k.1])


theorem weak_scale {L : Path ι} {f : ℝ → Op ι} (hf : WeakSol L f) (c : ℂ) :
    WeakSol L (fun u => c • f u) := by
  refine ⟨hf.1.const_smul c, fun b hb => ?_⟩
  obtain ⟨s,hs⟩ := hf.2 b hb
  refine ⟨s,fun t ht h X => ?_⟩
  simpa only [smul_mul_assoc, trace_smul,smul_eq_mul] using (hs t ht h X).const_mul c

theorem flow_equiv {L T : Path ι} (h : Evolution L T) {t : ℝ} (ht : 0 ≤ t) :
    ∃ e : Op ι ≃ₗ[ℂ] Op ι, T t = e := by
  have hsub (ρ σ : Op ι) : T t (ρ - σ) = T t ρ - T t σ :=
    (weak_eq h (trajectory h _) (weak_sub (trajectory h ρ) (trajectory h σ)) ht).mp (by rw [h.1]; rfl)
  let F : Op ι →ₗ[ℂ] Op ι :=
    { toFun := T t
      map_add' := by
        intro ρ σ
        have hs := hsub (ρ+σ) σ
        rw [add_sub_cancel_right] at hs
        exact (eq_sub_iff_add_eq.mp hs).symm
      map_smul' := by
        intro c ρ
        exact (weak_eq h (trajectory h _) (weak_scale (trajectory h ρ) c) ht).mp (by rw [h.1]; rfl) }
  have hi : Function.Injective F := by
    intro x y he
    have h0 := (weak_eq h (trajectory h x) (trajectory h y) ht).mpr he
    rw [h.1] at h0
    exact h0
  exact ⟨LinearEquiv.ofBijective F ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩,rfl⟩

/-- Solve at an arbitrary time. The inverse is only used to specify initial data. -/
theorem restart {L T : Path ι} (h : Evolution L T) {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    ∃ Q : Op ι →ₗ[ℂ] Op ι, T v = Q ∘ T u ∧
      ∀ ρ, ∃ f, WeakSol L f ∧ f u = ρ ∧ f v = Q ρ := by
  obtain ⟨e,he⟩ := flow_equiv h hu
  obtain ⟨d,hd⟩ := flow_equiv h (hu.trans hv)
  refine ⟨(e.symm.trans d).toLinearMap, ?_, fun ρ => ⟨_,trajectory h (e.symm ρ),?_,?_⟩⟩
  · funext ρ
    simp [he,hd]
  · rw [he,e.apply_symm_apply]
  · rw [hd]; rfl

end TwoD.A
