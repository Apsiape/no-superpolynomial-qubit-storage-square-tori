import LaneB.Gauge
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


theorem gauge_fix {w : S → ℝ} (hw : ∀ x, 0 ≤ w x) {b r : ℝ} (hb : 0 ≤ b)
    (hr : 0 ≤ r) (hr' : r < 1) {f : Alg d → Alg d} (hf : Continuous f)
    (hm : ∀ X, gauge w X ≤ b → gauge w (f X) ≤ b)
    (hc : ∀ X Y, gauge w X ≤ b → gauge w Y ≤ b →
      gauge w (f X - f Y) ≤ r*gauge w (X-Y)) :
    ∃ T, gauge w T ≤ b ∧ f T = T := by
  let u := fun n : ℕ => f^[n] 0
  have h0 : u 0 = 0 := rfl
  have hu (n : ℕ) : u (n+1) = f (u n) := Function.iterate_succ_apply' _ _ _
  have h1 (n : ℕ) : gauge w (u n) ≤ b := by
    induction n with
    | zero => rwa [h0,gauge_zero]
    | succ n ih => rw [hu]; exact hm _ ih
  have h2 (n : ℕ) : gauge w (u n - u (n+1)) ≤ b*r^n := by
    induction n with
    | zero => rw [h0,zero_sub,gauge_neg,pow_zero,mul_one]; exact h1 1
    | succ n ih =>
      rw [hu (n+1),hu n]
      apply (hc _ _ (h1 n) (by rw [← hu n]; exact h1 _)).trans
      rw [← hu n,pow_succ,← mul_assoc,mul_comm (b*_)]
      exact mul_le_mul_of_nonneg_left ih hr
  have h3 : CauchySeq u := SeminormedAddCommGroup.cauchySeq_of_le_geometric
    (C := b) hr' fun n => (gauge_dom hw _).trans (h2 n)
  obtain ⟨T,hT⟩ := cauchySeq_tendsto_of_complete h3
  refine ⟨T,le_of_tendsto ((gauge_cont w).continuousAt.tendsto.comp hT)
    (Eventually.of_forall h1),?_⟩
  have h4 : Tendsto (f ∘ u) atTop (𝓝 T) := by
    simpa only [Function.comp_def,hu] using (tendsto_add_atTop_iff_nat 1).mpr hT
  exact tendsto_nhds_unique (hf.continuousAt.tendsto.comp hT) h4

def defect (J T : Op ι) := -J-J*T-Tᴴ*J-Tᴴ*(1+J)*T

theorem defect_herm {J : Op ι} (hj : J.IsHermitian) (T : Op ι) : (defect J T).IsHermitian := by
  simp only [Matrix.IsHermitian,defect,conjTranspose_sub,conjTranspose_neg,conjTranspose_mul,
    conjTranspose_add,conjTranspose_one,conjTranspose_conjTranspose,hj.eq,mul_assoc]
  abel

theorem defect_cont (J : Op ι) : Continuous (defect J) := by
  change Continuous (fun T : Op ι => -J-J*T-star T*J-star T*(1+J)*T)
  fun_prop

theorem gauge_mul_bound {w : S → ℝ} (hw : ∀ x, 0 ≤ w x) {X Y : Alg d} {a b : ℝ}
    (hx : gauge w X ≤ a) (hy : gauge w Y ≤ b) : gauge w (X*Y) ≤ a*b :=
  (gauge_mul hw _ _).trans (mul_le_mul hx hy (gauge_nn hw _) ((gauge_nn hw _).trans hx))

theorem defect_bound {w : S → ℝ} (hw : ∀ x, 0 ≤ w x) {J T : Alg d} {j b : ℝ}
    (hj : gauge w J ≤ j) (ht : gauge w T ≤ b) :
    gauge w (defect J T) ≤ j + 2*j*b + (1+j)*b^2 := by
  have ha : gauge w Tᴴ ≤ b := by rwa [gauge_adj]
  have h1 := (gauge_add hw 1 J).trans (add_le_add (gauge_one w) hj)
  have h2 := (gauge_sub hw (-J) (J*T)).trans
    (add_le_add ((gauge_neg _ _).le.trans hj) (gauge_mul_bound hw hj ht))
  have h3 := (gauge_sub hw _ (Tᴴ*J)).trans (add_le_add h2 (gauge_mul_bound hw ha hj))
  exact ((gauge_sub hw _ (Tᴴ*(1+J)*T)).trans (add_le_add h3
    (gauge_mul_bound hw (gauge_mul_bound hw ha h1) ht))).trans_eq (by ring)

theorem defect_lip {w : S → ℝ} (hw : ∀ x, 0 ≤ w x) {J X Y : Alg d} {j b : ℝ}
    (hj : gauge w J ≤ j) (hx : gauge w X ≤ b) (hy : gauge w Y ≤ b) :
    gauge w (defect J X - defect J Y) ≤ (2*j+2*(1+j)*b)*gauge w (X-Y) := by
  have ha : gauge w Yᴴ ≤ b := by rwa [gauge_adj]
  have h1 := (gauge_add hw 1 J).trans (add_le_add (gauge_one w) hj)
  have hd : gauge w (X-Y) ≤ gauge w (X-Y) := le_rfl
  have hd' := (gauge_adj w (X-Y)).le
  have he : defect J X - defect J Y =
      -(J*(X-Y)) - (X-Y)ᴴ * J - (X-Y)ᴴ*(1+J)*X - Yᴴ*(1+J)*(X-Y) := by
    simp only [defect,conjTranspose_sub]
    noncomm_ring
  rw [he]
  have h2 := (gauge_sub hw (-(J*(X-Y))) ((X-Y)ᴴ*J)).trans
    (add_le_add ((gauge_neg _ _).le.trans (gauge_mul_bound hw hj hd)) (gauge_mul_bound hw hd' hj))
  have h3 := (gauge_sub hw _ ((X-Y)ᴴ*(1+J)*X)).trans
    (add_le_add h2 (gauge_mul_bound hw (gauge_mul_bound hw hd' h1) hx))
  exact ((gauge_sub hw _ (Yᴴ*(1+J)*(X-Y))).trans (add_le_add h3
    (gauge_mul_bound hw (gauge_mul_bound hw ha h1) hd))).trans_eq (by ring)


end TwoD.B
