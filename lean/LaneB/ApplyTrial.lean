import LaneB.Protected
import LaneB.OrderBand
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {τ υ ρ μ : Type} [Fintype τ] [DecidableEq τ] [Fintype υ] [DecidableEq υ]
  [Fintype ρ] [DecidableEq ρ] [Fintype μ] [DecidableEq μ]

def marginalRecover (R : Channel ι (ι × κ)) (X : Op ((υ × ι) × κ)) :=
  unassoc (rightAct R (trOut X))

theorem recover_mono (R : Channel ι (ι × κ)) :
    Monotone (marginalRecover (υ := υ) R) := by
  intro X Y h
  have he := rightAct_mono R (trOut_mono h)
  rw [Matrix.le_iff] at he ⊢
  exact he.submatrix _

theorem recover_smul (R : Channel ι (ι × κ)) (x : ℝ) (X : Op ((υ × ι) × κ)) :
    marginalRecover R (x • X) = x • marginalRecover R X := by
  rw [marginalRecover,trOut_smul,rightAct_smul]
  rfl

theorem recover_transfer (R : Channel ι (ι × κ)) {l u a b : ℝ} {X Y : Op ((υ × ι) × κ)}
    (hl : 0 < l) (hu : 0 < u) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : OrderBand l u X Y) (k : OrderBand a b (marginalRecover R Y) Y) :
    OrderBand (l*(a*u⁻¹)) (u*(b*l⁻¹)) (marginalRecover R X) X :=
  band_transfer hl hu ha hb _ (recover_mono R) (recover_smul R) h k

def actualOutput (R : Channel ι (ι × (κ × ρ))) (Q : Channel (ι × (κ × ρ)) μ)
    (X : Op (τ × ((υ × ι) × (κ × ρ)))) :=
  operate Q (operate R (keepOld X))

theorem trial_apply (R : Channel ι (ι × (κ × ρ))) (Q : Channel (ι × (κ × ρ)) μ)
    {X : Op (τ × ((υ × ι) × (κ × ρ)))} (hx : 0 ≤ X)
    {Y : Op ((υ × ι) × (κ × ρ))} {l u a b : ℝ} (hl : 0 < l) (hu : 0 < u)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : OrderBand l u (trFirst X) Y)
    (k : OrderBand a b (marginalRecover R Y) Y) :
    let D := actualOutput R Q X
    0 ≤ D ∧ trOut (unassoc D) = trOut (unassoc (keepOld X)) ∧
      OrderBand (l*(a*u⁻¹)) (u*(b*l⁻¹)) (trFirst D) (rightAct Q (reassoc (trFirst X))) := by
  have he := recover_transfer R hl hu ha hb h k
  dsimp only [actualOutput]
  refine ⟨operate_pos _ (operate_pos _ (keepOld_pos hx)),?_,?_⟩
  · rw [exact_protection,exact_protection]
  · rw [operated_marginal,operated_marginal,keepOld_first]
    have hm : Monotone (reassoc (ι := υ) (κ := ι) (τ := κ × ρ)) := by
      intro A B hab
      rw [Matrix.le_iff] at hab ⊢
      exact hab.submatrix _
    exact band_map (rightAct Q) (fun _ _ hz => rightAct_mono Q hz)
      (fun t Z => rightAct_smul Q Z t) (band_map reassoc hm (by intros; rfl) he)


end TwoD.B
