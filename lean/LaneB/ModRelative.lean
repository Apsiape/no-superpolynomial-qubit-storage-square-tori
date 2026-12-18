import LaneB.ModBounds
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


def EchoGrowth (A B Y L : Op ι) (M u : ℝ) := ∀ t : ℝ,
  ‖similarity (Y*L) (echo A B t)‖ * ‖similarity (Y*L) (echo B A t)‖ ≤ M * Real.exp (u*|t|)

theorem mod_lower {w : S → ℝ} (hw : ∀ x, 0 ≤ w x) {A B Y L : Alg d}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (hy : IsUnit Y) (hl : IsUnit L)
    {v C M u : ℝ} (hc : 0 ≤ C) (hm : 0 ≤ M)
    (dh : Driven w (zLog (dressed B Y)) v) (hf : FreeAt w (zPolar (dressed B Y)))
    (hr : ∀ E, ‖similarity L E‖ ≤ C*gauge w E)
    (hg : EchoGrowth A B Y L M u) (E : Alg d) (t : ℝ) :
    let D := boltz (1/2) A * (Y*L)
    let F := modPath A B (zLog (dressed B Y)) E
    ‖similarity D (F (bottom t))‖ ≤ M*C*gauge w E*Real.exp ((u+v)*|t|) := by
  let X := dressed B Y
  let V := zPolar X
  let H := zLog X
  let Y' := Vᴴ*evolve H E t*V
  have h1 : ‖similarity L Y'‖ ≤ C*(gauge w E * Real.exp (v*|t|)) := by
    apply (hr _).trans
    unfold Y'
    rw [free_gauge (zPolar_unitary (dressed_unit hb hy)) hf]
    exact mul_le_mul_of_nonneg_left (driven_evolve hw (zLog_herm _) dh E t) hc
  dsimp only
  rw [bottom_mod ha hb hy hl]
  apply (norm_mul_le _ _).trans
  apply (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans
  rw [mul_right_comm,add_mul u v,Real.exp_add]
  exact (mul_le_mul (hg t) h1 (norm_nonneg _) (by positivity)).trans_eq (by ring)

def relativeCost (M C u v : ℝ) := gaussFactor (u+v)*M*C

theorem mod_splitter {w : S → ℝ} (hw : ∀ x, 0 ≤ w x) {A B Y L : Alg d}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (hy : IsUnit Y) (hl : IsUnit L)
    {v C M u : ℝ} {n : ℕ} (hv : 0 ≤ v) (hc : 0 ≤ C) (hm : 0 ≤ M)
    (da : Driven w A v) (db : Driven w B v)
    (dh : Driven w (zLog (dressed B Y)) v) (hf : FreeAt w (zPolar (dressed B Y)))
    (hn : modSpeed A B (zLog (dressed B Y)) v + 1 ≤ 2^n)
    (hr : ∀ E, ‖similarity L E‖ ≤ C*gauge w E)
    (hg : EchoGrowth A B Y L M u) :
    Splitter w (boltz (1/2) A * (Y*L)) (modSplit ha hb (zLog_herm (dressed B Y)))
      (splitCost n v) (relativeCost M C u v) := by
  intro E he
  refine ⟨mod_split_sum ha hb _ he,mod_gauge hw hv ha hb _ da db dh hn E,?_⟩
  rw [mod_split_eq]
  have hE := gauge_nn hw E
  apply (split_similarity (mod_diff _ _ _ _) (mod_mild ha hb (zLog_herm _) E) _
    (by positivity) (mod_lower hw ha hb hy hl hc hm dh hf hr hg E)).trans_eq
  unfold relativeCost gaussFactor
  ring


end TwoD.B
