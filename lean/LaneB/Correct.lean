import LaneB.GaugeFix
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


def Splitter (w : S → ℝ) (D : Alg d) (R : Alg d →L[ℂ] Alg d) (K H : ℝ) :=
  ∀ E, E.IsHermitian →
    R E + (R E)ᴴ = E ∧ gauge w (R E) ≤ K*gauge w E ∧ ‖similarity D (R E)‖ ≤ H*gauge w E

theorem defect_small {K j : ℝ} (hk : 1 ≤ K) (hj : 0 ≤ j) (hs : K^2*j ≤ 1/32) :
    let b := 2*K*j
    (j + 2*j*b + (1+j)*b^2 ≤ 2*j) ∧ K*(2*j+2*(1+j)*b) < 1 := by
  intro b
  have hk' := zero_le_one.trans hk
  have h1 := mul_le_mul_of_nonneg_right (show K ≤ K^2 by nlinarith) hj
  have h2 := mul_le_mul_of_nonneg_right hk hj
  have h3 : 1+j ≤ 2 := by linarith
  have h4 : 0 ≤ b := by unfold b; positivity
  constructor
  · have h5 := mul_le_mul_of_nonneg_right h3 (sq_nonneg b)
    have h6 : 2*j*b ≤ 4*(1/32)*j := by
      unfold b
      nlinarith [mul_le_mul_of_nonneg_right (h1.trans hs) hj]
    have h7 : b^2 ≤ 4*(1/32)*j := by
      unfold b
      nlinarith [mul_le_mul_of_nonneg_right hs hj]
    linarith
  · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3
        (by norm_num : (0:ℝ) ≤ 2)) h4)) hk') _
    unfold b
    nlinarith

theorem correct_gram {w : S → ℝ} (hw : ∀ x, 0 ≤ w x)
    {D J : Alg d} {R : Alg d →L[ℂ] Alg d} {K H j : ℝ}
    (hr : Splitter w D R K H) (hk : 1 ≤ K) (hh : 0 ≤ H)
    (hj : J.IsHermitian) (hj' : gauge w J ≤ j) (hs : K^2*j ≤ 1/32) :
    ∃ T : Alg d, (1+T)ᴴ*(1+J)*(1+T) = 1 ∧ gauge w T ≤ 2*K*j ∧
      ‖similarity D T‖ ≤ H*(2*j) := by
  have hn := (gauge_nn hw _).trans hj'
  have hk' := zero_le_one.trans hk
  let b := 2*K*j
  let r := K*(2*j+2*(1+j)*b)
  let f := fun T => R (defect J T)
  have hb : 0 ≤ b := by unfold b; positivity
  obtain ⟨h1,h2⟩ := defect_small hk hn hs
  have hr' : 0 ≤ r := by unfold r; positivity
  have hm (X : Alg d) (hx : gauge w X ≤ b) : gauge w (f X) ≤ b := by
    apply (hr _ (defect_herm hj X)).2.1.trans
    exact (mul_le_mul_of_nonneg_left ((defect_bound hw hj' hx).trans h1) hk').trans_eq
      (by unfold b; ring)
  have hc (X Y : Alg d) (hx : gauge w X ≤ b) (hy : gauge w Y ≤ b) :
      gauge w (f X-f Y) ≤ r*gauge w (X-Y) := by
    unfold f r
    rw [← map_sub,mul_assoc K]
    apply (hr _ ((defect_herm hj X).sub (defect_herm hj Y))).2.1.trans
    exact mul_le_mul_of_nonneg_left (defect_lip hw hj' hx hy) hk'
  obtain ⟨T,hT,ht⟩ := gauge_fix hw hb hr' h2 (R.continuous.comp (defect_cont J)) hm hc
  change R (defect J T) = T at ht
  obtain ⟨h3,_,h4⟩ := hr _ (defect_herm hj T)
  rw [ht] at h3 h4
  exact ⟨T,gram_correct J T h3,hT,h4.trans
    (mul_le_mul_of_nonneg_left ((defect_bound hw hj' hT).trans h1) hh)⟩


end TwoD.B
