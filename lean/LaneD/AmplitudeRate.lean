import LaneD.Prices
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open Real TwoD.A TwoD.B
variable {R s : ℝ}

theorem return_exp (s : ℝ) : share s (1/2+s) = 1-2*s := by
  rw [share,add_sub_cancel_right];ring

theorem split_price {W T A C E : ℝ} (hW : 0 ≤ W) (hT : 0 ≤ T) (hA : 0 ≤ A)
    (hC : 0 ≤ C) (hE : 0 ≤ E) (hs : 0 ≤ s) (hq : s ≤ 1/4)
    {w : ℝ} (hw : C ≤ exp w) :
    W^2 * halfPrice s W T (A*C*E^s) ≤
      2 * W^2 * ((A*exp w*exp (1+(decay*s)^2)) ^ (2*s) *
        (exp 1*(1+W*T*W)) ^ (1-2*s)) * E^(2*s^2) := by
  have hr := Real.rpow_nonneg hE s
  rw [halfPrice,return_exp,sub_sub_cancel,mul_right_comm (A*C),
    Real.mul_rpow (by positivity) hr,← Real.rpow_mul hE,show s*(2*s)=2*s^2 by ring]
  have he : 0 ≤ 1-2*s := by linarith
  apply le_trans (b := 2 * W^2 * ((A*C*exp (1+(decay*s)^2)) ^ (2*s) *
        (exp 1*(1+W*T*W)) ^ (1-2*s)) * E^(2*s^2))
  · exact le_of_eq (by ring)
  · gcongr

theorem price_rate (b : Bounds) (hR : 0 ≤ R) (hs : 0 < s) (hq : s ≤ 1/4)
    (k : ℕ) {q : ℝ} (hq' : 0 < q) :
    ∃ a : ℝ, 0 < a ∧ ∀ x : Sizes R, ∀ {C E : ℝ}, 0 ≤ C → C ≤ exp x.h →
      0 ≤ E → E ≤ exp (-a*x.h) →
      (pairWall b s x.m)^2 * localError b s x.m k x.n x.l C E ≤ exp (-q*x.h) := by
  obtain ⟨p,hp,h⟩ := expense_grows b hR hs.le hq k
  let a := (p+q)/(2*s^2)
  refine ⟨a,by unfold a;positivity,fun x C E hC hC' he he' => ?_⟩
  apply (split_price (pairWall_pos b s x.m).le (frontPrice_pos b s x.m k x.n).le
    (fee_nn b s x.m k x.n x.l) hC he hs.le hq hC').trans
  have hu := mul_le_mul (h x).2 (Real.rpow_le_rpow he he' (by positivity : 0 ≤ 2*s^2))
    (Real.rpow_nonneg he _) (exp_pos _).le
  rw [← Real.exp_mul,← Real.exp_add,show p*x.h + -a*x.h*(2*s^2) = -q*x.h by
    unfold a;field_simp;ring] at hu
  exact hu

theorem time_exponent {D a : ℝ} (hd : 0 < D) (ha : 0 < a) :
    ∃ p : ℝ, 0 < p ∧ ∀ B : ℝ, 0 < B → ∀ᶠ N : ℝ in atTop,
      ∀ h T : ℝ, h ≤ D*log N → N^p ≤ T →
        B * N^2 / T ≤ exp (-a*h) := by
  let p := 3+a*D
  refine ⟨p,by unfold p;positivity,fun B hB => ?_⟩
  filter_upwards [eventually_ge_atTop B] with N hn
  have hN := hB.trans_le hn
  intro h T hh ht
  have hx : 0 < T := (Real.rpow_pos_of_pos hN p).trans_le ht
  calc
    _ ≤ N * N^2 / N^p := by gcongr
    _ = exp (-a*(D*log N)) := by
      rw [Real.rpow_def_of_pos hN]
      have h1 : N*N^2 = exp (log N * 3) := by
        rw [show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num,mul_comm (log N),Real.exp_nat_mul,Real.exp_log hN]; ring
      rw [h1,← Real.exp_sub];unfold p;congr 1;ring
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hh (neg_nonpos.mpr ha.le))

end TwoD.D
