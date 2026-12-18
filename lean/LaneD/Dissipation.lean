import StatementsD
import LaneA.Cone
import LaneA.Observe
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

theorem markov_star {M : Op ι → Op ι} (hm : Markov M) (X : Op ι) :
    M Xᴴ = (M X)ᴴ := by
  obtain ⟨K,n,J,hM⟩ := A.markov_split hm
  simp only [hM,conjTranspose_add,conjTranspose_mul,conjTranspose_sum,
    conjTranspose_conjTranspose,mul_assoc,add_comm]

theorem markov_square {M : Op ι → Op ι} (hm : Markov M) (X : Op ι) :
    (M (Xᴴ*X) - (M X)ᴴ * X - Xᴴ * M X).PosSemidef := by
  obtain ⟨K,n,J,hM⟩ := A.markov_split hm
  have he : M (Xᴴ*X) - (M X)ᴴ * X - Xᴴ * M X + Xᴴ * M 1 * X =
      ∑ j, (bracket X (J j))ᴴ * bracket X (J j) := by
    simp only [hM,bracket,conjTranspose_add,conjTranspose_sub,conjTranspose_mul,conjTranspose_sum,
      conjTranspose_conjTranspose,add_mul,mul_add,sub_mul,mul_sub,mul_one,one_mul,
      Matrix.sum_mul,Matrix.mul_sum,Finset.sum_sub_distrib,mul_assoc]
    abel
  rw [A.markov_unital hm, mul_zero, zero_mul, add_zero] at he
  rw [he]
  exact nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun _ _ =>
    (posSemidef_conjTranspose_mul_self _).nonneg)

theorem right_diss [Nonempty ι] {H : Op ι} (hh : H.IsHermitian)
    {β : ℝ} {M : Op ι → Op ι} (hm : Markov M) (hs : GibbsStationary β H M) (X : Op ι) :
    (trace (gibbs β H * (Xᴴ * M X))).re ≤ 0 := by
  let W := G β H
  have hw : Wᴴ = W := (G_pd hh β).isHermitian.eq
  have h := (Complex.nonneg_iff.mp
    ((markov_square hm X).conjTranspose_mul_mul_same W).trace_nonneg).1
  rw [hw,trace_mul_comm _ W,← mul_assoc,show W * W = gibbs β H from G_sq hh β,
    mul_sub,mul_sub,trace_sub,trace_sub,hs,Complex.sub_re,Complex.sub_re,Complex.zero_re] at h
  have hσ : (gibbs β H)ᴴ = gibbs β H := by
    rw [← G_sq hh,conjTranspose_mul, (G_pd hh β).isHermitian.eq]
  have he := trace_conjTranspose (gibbs β H * (Xᴴ * M X))
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hσ,trace_mul_comm] at he
  rw [he] at h
  change 0 ≤ 0 - (trace (gibbs β H * (Xᴴ * M X))).re - _ at h
  linarith

theorem left_diss [Nonempty ι] {H : Op ι} (hh : H.IsHermitian)
    {β : ℝ} {M : Op ι → Op ι} (hm : Markov M) (hs : GibbsStationary β H M) (X : Op ι) :
    (trace (Xᴴ * gibbs β H * M X)).re ≤ 0 := by
  have h := right_diss hh hm hs Xᴴ
  rw [markov_star hm,conjTranspose_conjTranspose] at h
  have hσ : (gibbs β H)ᴴ = gibbs β H := by
    rw [← G_sq hh,conjTranspose_mul, (G_pd hh β).isHermitian.eq]
  have he := trace_conjTranspose (gibbs β H * (X * (M X)ᴴ))
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hσ,
    ← trace_mul_cycle Xᴴ (gibbs β H) (M X)] at he
  rw [he]
  exact h

open TwoD.A in
theorem stationary_dissipation [Nonempty ι] {H : Op ι} (hh : H.IsHermitian)
    {β : ℝ} (hb : 0 < β) {M : Op ι → Op ι} (hm : Markov M)
    (hs : GibbsStationary β H M) (X : Op ι) : (kms (G β H) X (M X)).re ≤ 0 := by
  obtain ⟨K,n,J,hM⟩ := markov_split hm
  let T : Op ι →ₗ[ℂ] Op ι := {
    toFun := M
    map_add' := by intros; simp only [hM,mul_add,add_mul,Finset.sum_add_distrib]; abel
    map_smul' := by intros; simp only [hM,smul_mul_assoc,mul_smul_comm,smul_add,
      Finset.smul_sum,RingHom.id_apply] }
  let W := G β H
  let f := fun z => trace (W * move H z Xᴴ * W * M (move H z X))
  have hf : Modes f := modes_trace (modes_mul (modes_mul
    (modes_mul (modes_const W) (modes_move hh Xᴴ)) (modes_const W)) (modes_lin T (modes_move hh X)))
  have hedge (t : ℝ) : (f (Complex.I*t + quarter β)).re ≤ 0 ∧
      (f (Complex.I*t - quarter β)).re ≤ 0 := by
    let Y := move H (Complex.I*t) X
    have hy : Yᴴ = move H (Complex.I*t) Xᴴ := by
      rw [show Y = _ from rfl,move_star hh]
      simp
    have hshift (Z : Op ι) : (move H (quarter β) Z)ᴴ = move H (-quarter β) Zᴴ := by
      rw [move_star hh]; simp [quarter]
    have hshift' (Z : Op ι) : (move H (-quarter β) Z)ᴴ = move H (quarter β) Zᴴ := by
      rw [move_star hh]; simp [quarter]
    have hw : W*W = gibbs β H := G_sq hh β
    constructor
    · have he := left_diss hh hm hs (move H (quarter β) Y)
      rw [← hw,hshift,← mul_assoc,← conj_shift H β Yᴴ,hy] at he
      unfold f
      rw [add_comm,move_add,move_add]
      exact he
    · have he := right_diss hh hm hs (move H (-quarter β) Y)
      rw [← hw,hshift',← mul_assoc, mul_assoc W W,conj_shift,hy,← mul_assoc] at he
      unfold f
      rw [sub_eq_add_neg, add_comm,move_add,move_add]
      simpa only [mul_assoc] using he
  have h0 : f 0 = kms (G β H) X (M X) := by simp [f,W,kms,move_zero]
  obtain ⟨hint,hval⟩ := shift_eval hb hf
  let g := fun t : ℝ => (kernel β t : ℂ) * (f (Complex.I*t + quarter β) + f (Complex.I*t - quarter β))
  have he : (∫ t : ℝ, (g t).re) = (∫ t : ℝ, g t).re := integral_re hint
  rw [← h0,← hval]
  refine le_trans he.symm.le ?_
  apply integral_nonpos
  intro t
  simp only [g,Complex.re_ofReal_mul,Complex.add_re]
  exact mul_nonpos_of_nonneg_of_nonpos (kernel_pos hb t).le
    (add_nonpos (hedge t).1 (hedge t).2)

end TwoD.D
