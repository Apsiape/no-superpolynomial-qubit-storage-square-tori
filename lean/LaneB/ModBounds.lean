import LaneB.GaussGauge
import LaneB.GaugeChange
import LaneB.ModEdge
import LaneB.Correct
import LaneB.Restore
import LaneB.BottomCost
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


def splitCost (n : ℕ) (v : ℝ) := (8*(n+1:ℝ)+1) * gaussFactor (3*v)

theorem splitCost_one (n : ℕ) (v : ℝ) : 1 ≤ splitCost n v :=
  one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    (gaussFactor_one _)

theorem mod_control {w : S → ℝ} (hw : ∀ x, 0 ≤ w x) {A B H : Alg d} {v : ℝ} {n : ℕ}
    (hv : 0 ≤ v) (ha : A.IsHermitian) (hb : B.IsHermitian) (hh : H.IsHermitian)
    (da : Driven w A v) (db : Driven w B v) (dh : Driven w H v)
    (hn : modSpeed A B H v + 1 ≤ 2^n) (E : Alg d) :
    SplitControl w (modPath A B H E) n (gaussFactor (3*v) * gauge w E) := by
  have hf (t : ℝ) : gauge w (modPath A B H E t) ≤ gauge w (modPath A B H E 0) *
      Real.exp (3*v*|t|) := by
    rw [mod_zero]
    exact mod_growth hw ha hb hh da db dh E t
  constructor
  · intro t
    simpa only [mod_zero] using gauss_gauge_far hw hf t
  · intro t ht
    have hx := mod_change hw hv ha hb hh da db dh E ht
    have he : gauge w (modPath A B H E t-modPath A B H E 0) ≤
        |t| * (modSpeed A B H v * gauge w (modPath A B H E 0)) := by rwa [mod_zero]
    apply (gauss_gauge_near hw ht he).trans
    rw [mod_zero,← mul_assoc ((2:ℝ)^n)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (hn.trans (le_mul_of_one_le_right (by positivity) (gaussFactor_one _)))
      (gauge_nn hw _)) (abs_nonneg _)

theorem mod_gauge {w : S → ℝ} (hw : ∀ x, 0 ≤ w x) {A B H : Alg d} {v : ℝ} {n : ℕ}
    (hv : 0 ≤ v) (ha : A.IsHermitian) (hb : B.IsHermitian) (hh : H.IsHermitian)
    (da : Driven w A v) (db : Driven w B v) (dh : Driven w H v)
    (hn : modSpeed A B H v + 1 ≤ 2^n) (E : Alg d) :
    gauge w (modSplit ha hb hh E) ≤ splitCost n v * gauge w E := by
  rw [mod_split_eq,splitCost,mul_assoc]
  exact split_gauge hw (mod_control hw hv ha hb hh da db dh hn E)
    (mod_diff _ _ _ _) (mod_mild ha hb hh _)

theorem similarity_unit {V : Alg d} (hv : V ∈ unitary (Alg d)) (E : Alg d) :
    ‖Vᴴ * E * V‖ = ‖E‖ := by
  have he := unitary_similarity hv E
  rwa [similarity_apply,unitary_inv hv] at he

def FreeAt (w : S → ℝ) (V : Alg d) := ∀ x, w x ≠ 0 → Miss x V

theorem free_gauge {w : S → ℝ} {V : Alg d} (hv : V ∈ unitary (Alg d))
    (hf : FreeAt w V) (E : Alg d) : gauge w (Vᴴ*E*V) = gauge w E := by
  rw [gauge,gauge,similarity_unit hv]
  apply congrArg (_+·)
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : w x = 0
  · simp [hx]
  have he (a b : Local d x) :
      bracket (unitAt d x a b) (Vᴴ*E*V) = Vᴴ * bracket (unitAt d x a b) E * V := by
    have h1 := (hf x hx a b).eq
    have h2 := congrArg Matrix.conjTranspose (hf x hx b a).eq
    rw [conjTranspose_mul,conjTranspose_mul,unit_adj] at h2
    rw [bracket,bracket,mul_sub,sub_mul,← mul_assoc,← mul_assoc,h2,mul_assoc _ V _,h1]
    simp only [mul_assoc]
  simp only [influence,he,similarity_unit hv]


end TwoD.B
