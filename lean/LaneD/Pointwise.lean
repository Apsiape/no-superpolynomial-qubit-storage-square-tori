import LaneD.ScanPayment
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

open Real

def unitPrice (b : Bounds) (β : ℝ) (c : Convention) (R s : ℝ) :=
  R ^ s⁻¹ * shortCost s decay (jumpCap b c R) * timeCost β

theorem unitPrice_pos (b : Bounds) {β R s : ℝ} (hb : 0 < β) (c : Convention) (hr : 0 < R)
    (hs : 0 < s) : 0 < unitPrice b β c R s :=
  mul_pos (mul_pos (Real.rpow_pos_of_pos hr _) (shortCost_pos hs _ _)) (timeCost_pos hb)

theorem power_payment {p B x R w y C D T G : ℝ} (hp : 0 ≤ p)
    (hB : 0 ≤ B) (hx : 0 ≤ x) (hr : 0 ≤ R) (hw : 0 < w) (hy : 0 ≤ y) (hc : 0 ≤ C)
    (h : B*w*x ≤ R*y) (h' : y^p ≤ C * D) (h'' : D ≤ w^p * (T*G)) :
    B^p*x^p ≤ R^p*C*T*G := by
  have he := Real.rpow_le_rpow (mul_nonneg (mul_nonneg hB hw.le) hx) h hp
  rw [mul_right_comm,Real.mul_rpow (mul_nonneg hB hx) hw.le,Real.mul_rpow hB hx,
    Real.mul_rpow hr hy] at he
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hw p)
  apply he.trans
  apply (mul_le_mul_of_nonneg_left (h'.trans (mul_le_mul_of_nonneg_left h'' hc))
    (Real.rpow_nonneg hr _)).trans
  exact le_of_eq (by ring)

variable {b : Bounds} {β R s v : ℝ} {h : Interaction d} {c : Convention}
    {ρ : Op (Config d × κ)} {f : ℂ → Op (Config d × κ)}

theorem scan_payment (hh : Bounded b β h) (hb : 0 < β) (hr : 0 < R)
    (hc : BareCalibration c β R) (hs : 0 < s) (hs' : s ≤ 1/4)
    (F : Tests d) (x : S) (a : Labels d x) (hf : DualTest f) (v t : ℝ)
    {B : ℝ} (hB : 0 < B) {l u : ℝ} (hl : l ∈ window) (hu : u ∈ window) :
    let H := energy h
    let z := vertical s v
    let P := reading z (β • H) (powM ρ z) f
    let g := normalize (D.wave P H (letter F x a)) t (sizeAt β B t)
    let J := jump c β l H (letter F x a)
    B^s⁻¹ * ‖scan (precision c) g u (bareCenter β l c)‖ ^ s⁻¹ ≤
      unitPrice b β c R s * exp (decay*|v|) *
        ∫ y, density β H J ρ y (t+u-offset l c) := by
  intro H z P g J
  let _ := config_ne d
  let K := TwoD.B.liftR κ (β • H)
  let X := TwoD.B.liftR κ (turn H (t+u-offset l c) J)
  have hk := energy_hermitian h
  have hk' : K.IsHermitian := TwoD.B.lift_herm (scaled_herm hk β)
  have h0 := scan_read hk (letter F x a) P hc (sizeAt_pos hB β t) hl t u
  unfold P at h0
  rw [reading_eq] at h0
  have h1 := short_error hk' ρ X hs hs' decay_pos.le
    (jump_cap hh F x a hr hc hl (t+u-offset l c))
    (R := fun y => TwoD.hs (powerError K ρ X (midZ y))^2)
    (fun y => by rw [vertical_mid]) (error_int hk' ρ X) v hf
  have hp : 1 ≤ s⁻¹ := one_le_inv₀ hs |>.mpr (by linarith)
  have h2 := density_compare hb hp t (offset_le hl c) (abs_le.mpr hu) hk J ρ
  have h3 := power_payment (inv_pos.mpr hs).le hB.le (norm_nonneg _) hr.le (exp_pos _)
    (norm_nonneg _) (mul_nonneg (shortCost_pos hs _ _).le (exp_pos _).le) h0 h1 h2
  exact h3.trans (by unfold unitPrice; apply le_of_eq;ring)

end TwoD.D
