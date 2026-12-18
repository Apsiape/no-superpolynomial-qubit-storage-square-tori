import LaneD.Recovery
import LaneB.Decay
import LaneB.Echo
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {K X Y : Op ι} {Q : Op (ι × κ)} {z : ℂ} {p q M N : ℝ}

theorem track_product (hp : 0 < p) (hq : 0 < q)
    (hx : ‖X‖ ≤ p) (hy : ‖move K z Y‖ ≤ q)
    (h1 : Tracked z K Q X M) (h2 : Tracked z K Q Y N) :
    Tracked z K Q (X*Y) (p*N+q*M) := by
  rw [Tracked,liftedErr_eq,lift_mul]
  rw [Tracked,liftedErr_eq] at h1 h2
  apply tested_prod h1 h2 hp hq ((lift_norm X).trans hx)
  rw [lift_move]
  exact (lift_norm _).trans hy

theorem track_unit (hq : 0 < q) (hx : ‖X‖ ≤ 1) (hy : ‖move K z Y‖ ≤ q)
    (h1 : Tracked z K Q X M) (h2 : Tracked z K Q Y N) :
    Tracked z K Q (X*Y) (N+q*M) := by
  simpa only [one_mul] using track_product one_pos hq hx hy h1 h2

theorem lifted_product (z : ℂ) (K : Op ι) (Q : Op (ι × κ)) (X Y : Op ι) :
    liftedErr z K Q (X*Y) =
      liftR κ X * liftedErr z K Q Y + liftedErr z K Q X * liftR κ (move K z Y) := by
  rw [liftedErr_eq,lift_mul,err_product,lift_move,liftedErr_eq,liftedErr_eq]

theorem lifted_one (z : ℂ) (K : Op ι) (Q : Op (ι × κ)) : liftedErr z K Q 1 = 0 := by
  rw [liftedErr_eq,B.lift_one,err,move_one,mul_one,one_mul,sub_self]

theorem track_reverse (hq : 0 < q) (hY : ‖Y‖ ≤ 1) (hy : ‖move K z Y‖ ≤ q)
    (h : X*Y = 1) (h1 : Tracked z K Q X M) : Tracked z K Q Y (q*M) := by
  have he := lifted_product z K Q X Y
  rw [h,lifted_one] at he
  have he' : liftedErr z K Q Y = -liftR κ Y * (liftedErr z K Q X * liftR κ (move K z Y)) := by
    have hh := congrArg (liftR κ Y * ·) he
    rw [mul_zero,mul_add,← mul_assoc,← lift_mul,mul_eq_one_comm.mp h,B.lift_one,one_mul] at hh
    rw [neg_mul,← eq_neg_iff_add_eq_zero.mpr hh.symm]
  rw [Tracked,he']
  exact tested_left_unit (tested_right h1 hq ((lift_norm _).trans hy))
    ((norm_neg _).le.trans ((lift_norm _).trans hY))

theorem clm_deriv {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →L[ℂ] F)
    {g : ℝ → E} {g' : E} {t : ℝ} (h : HasDerivAt g g' t) :
    HasDerivAt (fun s => L (g s)) (L g') t := by
  simpa using! (hasDerivAt_const t (L.restrictScalars ℝ)).clm_apply h

theorem tested_mvt {U A : ℝ → Op ι} (hz : U 0 = 0)
    (hd : ∀ t, HasDerivAt U (A t) t) (T : ℝ)
    (h : ∀ t ∈ uIcc 0 T, Tested z (A t) M) : Tested z (U T) (M*|T|) := by
  intro f hf
  let L := (trC ι).comp (ContinuousLinearMap.mul ℂ (Op ι) (f z))
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (clm_deriv L (hd t)).hasDerivWithinAt)
    (C := M) (fun t ht => h t ht f hf) (convex_uIcc 0 T) left_mem_uIcc right_mem_uIcc
  rw [hz,map_zero,sub_zero,sub_zero,Real.norm_eq_abs] at he
  exact he

theorem track_path {U A : ℝ → Op ι} (hu : ∀ t, U t ∈ unitary (Op ι))
    (h0 : U 0 = 1) (hd : ∀ t, HasDerivAt U (A t * U t) t) (T : ℝ)
    (hq : 0 < q) (hK : ∀ t ∈ uIcc 0 T, ‖move K z (U t)‖ ≤ q)
    (hA : ∀ t ∈ uIcc 0 T, Tracked z K Q (A t) M) :
    Tracked z K Q (U T) (q*M*|T|) := by
  let V := fun t => liftR κ (U t)
  let E := liftedErr z K Q
  have hv (t) : V t ∈ unitary (Op (ι × κ)) := lift_unitary (hu t)
  have he (t) : HasDerivAt (fun s => (V s)ᴴ * E (U s))
      ((V t)ᴴ * (E (A t) * liftR κ (move K z (U t)))) t := by
    have h1 : HasDerivAt V (liftR κ (A t * U t)) t := clm_deriv (liftC κ) (hd t)
    have h2 := h1.star.mul (clm_deriv E (hd t))
    have hc : HasDerivAt (fun s => (U s)ᴴ * U s)
        ((A t * U t)ᴴ * U t + (U t)ᴴ * (A t * U t)) t := (hd t).star.mul (hd t)
    have hg (s : ℝ) : (U s)ᴴ * U s = 1 := (hu s).1
    simp_rw [hg] at hc
    have hr := hc.unique (hasDerivAt_const t (1:Op ι))
    rw [conjTranspose_mul,← mul_assoc,← add_mul] at hr
    have hh := congrArg (· * (U t)ᴴ) hr
    rw [mul_assoc,show U t * (U t)ᴴ = 1 from (hu t).2,mul_one,zero_mul] at hh
    have hl := congrArg (liftC κ) (eq_neg_iff_add_eq_zero.mpr hh)
    rw [map_neg] at hl
    change liftR κ (_ * _) = -liftR κ (_ * _) at hl
    simp only [lift_mul,lift_adj] at hl
    convert h2 using 1
    simp only [E,V,star_eq_conjTranspose,lift_mul,conjTranspose_mul,lifted_product,
      hl,neg_mul,mul_add,mul_assoc,neg_add_cancel_left]
  have hn := tested_mvt (z := z) (by rw [h0];unfold E;rw [lifted_one,mul_zero]) he T
    (M := q*M) (fun t ht => tested_left_unit
      (tested_right (hA t ht) hq ((lift_norm _).trans (hK t ht)))
      (unitary_bound (unitary_star (hv t))))
  have hp := tested_left_unit hn (unitary_bound (hv T))
  rw [← mul_assoc,show V T * (V T)ᴴ = 1 from (hv T).2,one_mul] at hp
  exact hp

end TwoD.D
