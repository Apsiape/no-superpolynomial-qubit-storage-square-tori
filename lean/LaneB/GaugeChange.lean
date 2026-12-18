import LaneB.GaugePath
import LaneB.GaugeSlope
import LaneB.Modular
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


theorem driven_short {w : S → ℝ} (hw : ∀ x, 0 ≤ w x) {H : Alg d} {v : ℝ}
    (hv : 0 ≤ v) (hh : H.IsHermitian) (hd : Driven w H v) (E : Alg d)
    {t : ℝ} (ht : |t| ≤ 1) :
    gauge w (evolve H E t) ≤ gauge w E * Real.exp v := by
  apply (driven_evolve hw hh hd E t).trans
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_of_le_one_right hv ht)) (gauge_nn hw _)

theorem driven_change {w : S → ℝ} (hw : ∀ x, 0 ≤ w x) {H : Alg d} {v : ℝ}
    (hv : 0 ≤ v) (hh : H.IsHermitian) (hd : Driven w H v) (E : Alg d)
    {t : ℝ} (ht : |t| ≤ 1) :
    gauge w (evolve H E t - E) ≤ (2*‖H‖+v)*(gauge w E * Real.exp v) * |t| := by
  have hc : Continuous (evolve H E) :=
    continuous_iff_continuousAt.mpr fun u => (evolve_deriv _ _ u).continuousAt
  simpa only [evolve_zero] using gauge_at_zero hw hc (fun x hx => ⟨_,evolve_deriv H E x,
    (driven_comm hw hd _).trans (mul_le_mul_of_nonneg_left
      (driven_short hw hv hh hd E hx) (by positivity))⟩) ht

theorem gauge_telescope {w : S → ℝ} (hw : ∀ x, 0 ≤ w x) (X Y Z : Alg d) :
    gauge w (X-Z) ≤ gauge w (X-Y) + gauge w (Y-Z) := by
  simpa only [sub_add_sub_cancel] using gauge_add hw (X-Y) (Y-Z)

def modSpeed (A B H : Op ι) (v : ℝ) :=
  (2*‖A‖+v)*Real.exp v^3 + (2*‖B‖+v)*Real.exp v^2 + (2*‖H‖+v)*Real.exp v

theorem mod_change {w : S → ℝ} (hw : ∀ x, 0 ≤ w x) {A B H : Alg d} {v : ℝ}
    (hv : 0 ≤ v) (ha : A.IsHermitian) (hb : B.IsHermitian) (hh : H.IsHermitian)
    (da : Driven w A v) (db : Driven w B v) (dh : Driven w H v) (E : Alg d)
    {t : ℝ} (ht : |t| ≤ 1) :
    gauge w (modPath A B H E t - E) ≤ |t| * (modSpeed A B H v * gauge w E) := by
  let X := evolve H E t
  let Y := evolve B X t
  have hx : gauge w X ≤ gauge w E*Real.exp v := driven_short hw hv hh dh E ht
  have hy : gauge w Y ≤ gauge w E*Real.exp v*Real.exp v :=
    (driven_short hw hv hb db X ht).trans (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le)
  have h1 := driven_change hw hv ha da Y (t := -t) (by simpa)
  rw [abs_neg] at h1
  have h2 := driven_change hw hv hb db X ht
  have h3 := driven_change hw hv hh dh E ht
  rw [mod_real]
  apply (gauge_telescope hw _ Y E).trans
  apply (add_le_add h1 ((gauge_telescope hw Y X E).trans (add_le_add h2 h3))).trans
  apply le_trans (b := (2*‖A‖+v)*(gauge w E*Real.exp v*Real.exp v*Real.exp v)*|t| +
    ((2*‖B‖+v)*(gauge w E*Real.exp v*Real.exp v)*|t| +
    (2*‖H‖+v)*(gauge w E*Real.exp v)*|t|))
  · gcongr
  · exact le_of_eq (by unfold modSpeed; ring)

theorem mod_growth {w : S → ℝ} (hw : ∀ x, 0 ≤ w x) {A B H : Alg d} {v : ℝ}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (hh : H.IsHermitian)
    (da : Driven w A v) (db : Driven w B v) (dh : Driven w H v) (E : Alg d) (t : ℝ) :
    gauge w (modPath A B H E t) ≤ gauge w E * Real.exp (3*v*|t|) := by
  rw [mod_real]
  apply (driven_evolve hw ha da _ _).trans
  rw [abs_neg,show 3*v*|t| = v*|t|+v*|t|+v*|t| by ring,
    Real.exp_add,Real.exp_add,← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply (driven_evolve hw hb db _ _).trans
  exact mul_le_mul_of_nonneg_right (driven_evolve hw hh dh _ _) (Real.exp_pos _).le


end TwoD.B
