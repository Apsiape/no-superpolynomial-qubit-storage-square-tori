import LaneB.Auxiliary
import LaneB.AuxCost
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {τ : Type} [Fintype τ] [DecidableEq τ]

def auxRelative (D : Op (τ × ι)) : Op ι →L[ℂ] Op (τ × ι) := LinearMap.toContinuousLinearMap {
  toFun := fun X => similarity D (external τ X)
  map_add' := by intro X Y; rw [map_add,map_add]
  map_smul' := by intro a X; rw [map_smul,similarity_apply,mul_smul_comm,smul_mul_assoc]; rfl }

theorem auxRelative_apply (D : Op (τ × ι)) (X : Op ι) :
    auxRelative D X = similarity D (external τ X) := rfl

theorem outer_bottom {A B Y : Op ι} {L : Op (τ × ι)} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hy : IsUnit Y) (hl : IsUnit L) (E : Op ι) (t : ℝ) :
    let X := dressed B Y
    let M := zLog X
    let V := zPolar X
    let D := external τ (boltz (1/2) A) * (external τ Y*L)
    auxRelative D (modPath A B M E (bottom t)) =
      auxRelative (external τ Y*L) (echo A B t) *
      auxRelative L (Vᴴ * evolve M E t * V) * auxRelative (external τ Y*L) (echo B A t) := by
  intro X M V D
  rw [modPath,rightOrbit_inv,show M = zLog (dressed B Y) from rfl,left_bottom hb hy,
    ← echo_adj ha hb,evolve,← adj_wave (zLog_herm _)]
  simp only [auxRelative_apply,external_mul,external_inv,external_adj]
  exact bottom_factor (external_unit (boltz_pd ha _).isUnit) hl (external_unitary (echo_unitary ha hb t))
    (external_unitary (zPolar_unitary (dressed_unit hb hy)))
    (external_unitary (wave_unitary (zLog_herm _) _)) (external τ E)


def AuxGrowth (A B Y : Op ι) (L : Op (τ × ι)) (M u : ℝ) := ∀ t : ℝ,
  ‖auxRelative (external τ Y*L) (echo A B t)‖ * ‖auxRelative (external τ Y*L) (echo B A t)‖ ≤ M * Real.exp (u*|t|)

theorem outer_lower {w : S → ℝ} (hw : ∀ x, 0 ≤ w x) {A B Y : Alg d} {L : Op (τ × Config d)}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (hy : IsUnit Y) (hl : IsUnit L)
    {v C M u : ℝ} (hc : 0 ≤ C) (hm : 0 ≤ M)
    (dh : Driven w (zLog (dressed B Y)) v) (hf : FreeAt w (zPolar (dressed B Y)))
    (hr : ∀ E, ‖auxRelative L E‖ ≤ C*gauge w E)
    (hg : AuxGrowth A B Y L M u) (E : Alg d) (t : ℝ) :
    let D := external τ (boltz (1/2) A) * (external τ Y*L)
    let F := modPath A B (zLog (dressed B Y)) E
    ‖auxRelative D (F (bottom t))‖ ≤ M*C*gauge w E*Real.exp ((u+v)*|t|) := by
  let X := dressed B Y
  let V := zPolar X
  let H := zLog X
  let Y' := Vᴴ*evolve H E t*V
  have h1 : ‖auxRelative L Y'‖ ≤ C*(gauge w E * Real.exp (v*|t|)) := by
    apply (hr _).trans
    unfold Y'
    rw [free_gauge (zPolar_unitary (dressed_unit hb hy)) hf]
    exact mul_le_mul_of_nonneg_left (driven_evolve hw (zLog_herm _) dh E t) hc
  dsimp only
  rw [outer_bottom ha hb hy hl]
  apply (norm_mul_le _ _).trans
  apply (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans
  rw [mul_right_comm,add_mul u v,Real.exp_add]
  exact (mul_le_mul (hg t) h1 (norm_nonneg _) (by positivity)).trans_eq (by ring)


theorem outer_splitter {w : S → ℝ} (hw : ∀ x, 0 ≤ w x) {A B Y : Alg d} {L : Op (τ × Config d)}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (hy : IsUnit Y) (hl : IsUnit L)
    {v C M u : ℝ} {n : ℕ} (hv : 0 ≤ v) (hc : 0 ≤ C) (hm : 0 ≤ M)
    (da : Driven w A v) (db : Driven w B v)
    (dh : Driven w (zLog (dressed B Y)) v) (hf : FreeAt w (zPolar (dressed B Y)))
    (hn : modSpeed A B (zLog (dressed B Y)) v + 1 ≤ 2^n)
    (hr : ∀ E, ‖auxRelative L E‖ ≤ C*gauge w E)
    (hg : AuxGrowth A B Y L M u) :
    ImageSplitter w (auxRelative (external τ (boltz (1/2) A) * (external τ Y*L))) (modSplit ha hb (zLog_herm (dressed B Y)))
      (splitCost n v) (relativeCost M C u v) := by
  intro E he
  refine ⟨mod_split_sum ha hb _ he,mod_gauge hw hv ha hb _ da db dh hn E,?_⟩
  rw [mod_split_eq]
  have hE := gauge_nn hw E
  apply (split_image (mod_diff _ _ _ _) (mod_mild ha hb (zLog_herm _) E) _
    (by positivity) (outer_lower hw ha hb hy hl hc hm dh hf hr hg E)).trans_eq
  unfold relativeCost gaussFactor
  ring


end TwoD.B
