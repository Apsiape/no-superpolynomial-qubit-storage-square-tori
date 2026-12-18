import LaneD.Paired
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {b : Bounds} {β : ℝ} {h : Interaction d} {I : Finset (Fin h.count)}

theorem move_tensor (H : Op ι) (K : Op κ) (X : Op ι) (Y : Op κ) (z : ℂ) :
    move (combined H K) z (X ⊗ₖ Y) = move H z X ⊗ₖ move K z Y := by
  rw [move,combined_ce,combined_ce,← mul_kronecker_mul,← mul_kronecker_mul,move,move]

theorem error_tensor {H : Op ι} {K : Op κ} [Nonempty κ] (hk : K.IsHermitian)
    (X : Op ι) (Y : Op κ) (Q : Op ι) (z : ℂ) :
    err (combined H K) z (Q ⊗ₖ powM (gibbs 1 K) z) (X ⊗ₖ Y) =
      ((1:Op ι) ⊗ₖ Y) * (err H z Q X ⊗ₖ powM (gibbs 1 K) z) := by
  have h := thermal_err hk Y z
  rw [powerError,err,sub_eq_zero] at h
  rw [err,move_tensor,← mul_kronecker_mul,← mul_kronecker_mul,← h,
    ← mul_kronecker_mul,one_mul,err,sub_kronecker]

theorem pair_track [Nonempty ι] {H K X Y : Op ι} {Q : Op (ι × κ)} {z : ℂ} {M : ℝ}
    (hk : K.IsHermitian) (hy : ‖Y‖ ≤ 1) (ht : Tracked z H Q X M) :
    Tested z (err (big κ H K) z (Q ⊗ₖ powM (gibbs 1 K) z) (liftR κ X ⊗ₖ Y)) M := by
  rw [big,error_tensor hk]
  have hi : ‖(1:Op (ι × κ)) ⊗ₖ Y‖ ≤ 1 :=
    (op_tensor _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hy).trans
      (unitary_bound (one_mem _)))
  rw [Tracked,liftedErr_eq] at ht
  exact tested_left_unit (tested_tensor ht (gibbs_pd hk 1) (trace_gibbs hk 1)) hi

theorem track_site_unit {F : Tests d} {z : ℂ} {Q : Op (Config d × κ)} {M : ℝ}
    (hb : Bounded b β h) (hm : 0 ≤ M) (he : UniformTrack z β (energy h) Q F M)
    (x : S) (a c : Local d x) :
    Tracked z (β • energy h) Q (unitAt d x a c) ((b.d₀:ℝ)^2*M) := by
  have hx (j : Labels d x) := he 0 x j
  simp only [turn_zero (energy_hermitian h),sizeAt,abs_zero,mul_zero,Real.exp_zero,mul_one] at hx
  rw [unitAt,site_expand F]
  apply track_mono (track_sum Finset.univ (fun j => F.F x j c a • letter F x j)
    (fun _ => M) (fun j _ => track_mono (track_scale (hx j) (F.F x j c a))
      (mul_le_of_le_one_left hm (test_entry F x j c a))))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  simp only [Labels,Fintype.card_fin,Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (Nat.cast_le.mpr (hb.1 x).1) 2) hm

theorem tested_error_sum {K Q : Op ι} {z : ℂ} {M : ℝ} {α : Type} [Fintype α]
    (X : α → Op ι) (h : ∀ i, Tested z (err K z Q (X i)) M) :
    Tested z (err K z Q (∑ i, X i)) (Fintype.card α * M) := by
  have ht := tested_sum Finset.univ (fun i => errC K z Q (X i)) (fun _ => M) (fun i _ => h i)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← map_sum] at ht
  exact ht

theorem single_swap {F : Tests d} {z : ℂ} {Q : Op (Config d × κ)} {M : ℝ}
    (hb : Bounded b β h) (hm : 0 ≤ M) (he : UniformTrack z β (energy h) Q F M)
    {K : Alg d} (hk : K.IsHermitian) (x : S) :
    Tested z (err (big κ (β • energy h) K) z (Q ⊗ₖ powM (gibbs 1 K) z)
      (weave κ (siteSwap d {x}))) ((b.d₀:ℝ)^4*M) := by
  let _ := config_ne d
  simp only [exchange_single,weave_sum,weave_tensor]
  apply tested_mono (C := (b.d₀:ℝ)^4*M)
    (B := Fintype.card (Local d x) * (Fintype.card (Local d x) * ((b.d₀:ℝ)^2*M)))
  · exact tested_error_sum _ (fun a => tested_error_sum _ (fun c =>
      pair_track hk (unit_norm x c a) (track_site_unit hb hm he x a c)))
  · simp only [Local,Fintype.card_fin]
    have hu : (d.dim x : ℝ) ≤ b.d₀ := Nat.cast_le.mpr (hb.1 x).1
    apply le_trans (b := (b.d₀:ℝ) * (b.d₀ * ((b.d₀:ℝ)^2*M)))
    · gcongr
    · exact le_of_eq (by ring)

end TwoD.D
