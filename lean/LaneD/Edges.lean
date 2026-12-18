import LaneD.Test
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

open TwoD.B

theorem around_one {A B X : Op ι} (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (hx : ‖X‖ ≤ 1) :
    ‖A * X * B‖ ≤ 1 := by
  apply (norm_mul_le _ _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) hb).trans
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ha).trans hx)

theorem weighted_test {ρ : Op ι} (hp : ρ.PosDef) (ht : trace ρ = 1)
    {z : ℂ} (hz : z.re = 1) {A B X : Op ι}
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (hx : ‖X‖ ≤ 1) :
    ‖trace (A * powM ρ z * B * X)‖ ≤ 1 := by
  rw [mul_assoc,mul_assoc,trace_mul_comm A,mul_assoc]
  exact (powM_trace hp ht hz _).trans (around_one hb ha hx)

theorem response_left (τ : Op ι) {ρ : Op ι} (hp : ρ.PosDef) (ht : trace ρ = 1)
    {T : SuperC ι} {E : Channel ι ι} (hE : E.act = ⇑T)
    (z : ℂ) (hz : z.re = 0) : ‖response τ ρ T z‖ ≤ 1 := by
  have ha := unitary_bound (powM_unitary τ (show (z/2).re = 0 by simp [hz]))
  have hb := unitary_bound (powM_unitary τ (show (-z/2).re = 0 by simp [hz]))
  rw [response,← hE,channel_dual,testWeight]
  apply weighted_test hp ht (by simp [hz]) ha ha
  have h : pull E.K 1 ≤ 1 := by rw [pull_one,E.tp]
  exact (pull_norm E.K h (kmsTest τ ρ z)).trans
    (around_one hb hb (unitary_bound (powM_unitary ρ hz)))

theorem reversed_contraction {τ : Op ι} (hp : τ.PosDef)
    {E : Channel ι ι} (he : E.act τ = τ) (B : Op ι) :
    let G := powM τ (1/2)
    let R := powM τ (-(1/2))
    ‖R * E.act (G * B * G) * R‖ ≤ ‖B‖ := by
  intro G R
  let K := fun j => (R * E.K j * G)ᴴ
  have hr : Rᴴ = R := by simp [R,powM_adj]
  have hg : Gᴴ = G := (powM_half_pd _).isHermitian.eq
  have h (X : Op ι) : pull K X = R * E.act (G * X * G) * R := by
    simp only [pull,K,Channel.act,Matrix.mul_sum,Matrix.sum_mul,conjTranspose_conjTranspose,
      conjTranspose_mul,hr,hg,mul_assoc]
  have hi : pull K 1 = 1 := by
    rw [h,mul_one,show G * G = τ from powM_sq hp,he]
    unfold R
    conv_lhs => arg 1;arg 2; rw [← powM_one hp]
    rw [← powM_add,← powM_add,show -(1/2:ℂ) + 1 + -(1/2) = 0 by norm_num,powM_zero]
  rw [← h]
  exact pull_norm K hi.le _

theorem response_right {τ ρ : Op ι} (hτ : τ.PosDef) (hp : ρ.PosDef) (ht : trace ρ = 1)
    {T : SuperC ι} {E : Channel ι ι} (hE : E.act = ⇑T) (hs : T τ = τ)
    (z : ℂ) (hz : z.re = 1) : ‖response τ ρ T z‖ ≤ 1 := by
  let U := powM τ ((z-1)/2)
  let V := powM τ ((1-z)/2)
  let G := powM τ (1/2)
  let R := powM τ (-(1/2))
  let B := U * powM ρ (1-z) * U
  have hu : ‖U‖ ≤ 1 := unitary_bound (powM_unitary τ (by simp [hz]))
  have hv : ‖V‖ ≤ 1 := unitary_bound (powM_unitary τ (by simp [hz]))
  have hb : ‖B‖ ≤ 1 :=
    around_one hu hu (unitary_bound (powM_unitary ρ (by simp [hz])))
  have h1 : testWeight τ ρ z = G * B * G := by
    unfold testWeight B G U
    rw [← mul_assoc,← mul_assoc,← powM_add,mul_assoc _ (powM τ ((z-1)/2)),← powM_add,
      show 1/2 + (z-1)/2 = z/2 by ring,show (z-1)/2 + 1/2 = z/2 by ring]
  have h2 : kmsTest τ ρ z = R * (V * powM ρ z * V) * R := by
    unfold kmsTest R V
    rw [← mul_assoc,← mul_assoc,← powM_add,mul_assoc _ (powM τ ((1-z)/2)),← powM_add,
      show -(1/2) + (1-z)/2 = -z/2 by ring,show (1-z)/2 + -(1/2) = -z/2 by ring]
  have he : E.act τ = τ := by rw [hE,hs]
  rw [response,h1,h2,← hE,← mul_assoc,trace_mul_comm _ R,← mul_assoc,
    ← mul_assoc,trace_mul_comm]
  exact weighted_test hp ht hz hv hv ((reversed_contraction hτ he B).trans hb)

theorem response_bound {τ ρ : Op ι} (hτ : τ.PosDef) (hp : ρ.PosDef) (ht : trace ρ = 1)
    {T : SuperC ι} {E : Channel ι ι} (hE : E.act = ⇑T) (hs : T τ = τ)
    (z : ℂ) (hz : z.re ∈ Icc (0:ℝ) 1) : ‖response τ ρ T z‖ ≤ 1 := by
  simpa only [Real.one_rpow,mul_one] using
    slab_three (slab_response τ ρ T) zero_lt_one
      (response_left τ hp ht hE) (response_right hτ hp ht hE hs) (z := z) hz

end TwoD.D
