import LaneD.Circuit
import LaneD.JunctionRecords
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

open TwoD.J
attribute [local irreducible] TwoD.J.members
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}
variable {δ : ℝ} {A : Table e n}

variable {ω ρ : Op (Config e × κ)} {P : JointIdx n → PairState (Config e) κ}
  {α : ℝ}

def Uses (s : Finset S) (E : Channel (Config d) (Config d)) :=
  ∀ X, Supported d s (adjAct E X)

def BothClose (α : ℝ) (X : PairState ι κ) (ρ : Op (ι × κ)) :=
  ∀ b T, HC T → |(trace (X * readLeg b T)).re - (trace (ρ*T)).re| ≤ α

def CanSplit (α : ℝ) (ρ : Op (ι × κ)) :=
  ∃ X : PairState ι κ, IsState X ∧ BothClose α X ρ

theorem sum_pairs_side {E : Type} [AddCommMonoid E] (b : Bool) (V : JointIdx n → E) :
    (∑ j, V j) = ∑ r, ∑ t, V (pairIdx b r t) := by
  rw [Fintype.sum_prod_type]
  cases b
  · rfl
  · exact Finset.sum_comm

theorem pair_channels (Q : Bool → RecordVec n → Channel ι ι) (j : JointIdx n) :
    ∃ C : Channel (ι × ι) (ι × ι), ∀ b X, adjAct C (leg b X) =
      leg b (adjAct (Q b (readSide b j)) X) :=
  paired_channel (fun b => Q b (readSide b j))

theorem routed_action (hp : Routed g hn δ ω P)
    (Q : Bool → RecordVec n → Channel (Config e) (Config e))
    (hq : ∀ b r, Uses (survives g b (patternAt hn Finset.univ r)) (Q b r))
    (C : JointIdx n → Channel (Config e × Config e) (Config e × Config e))
    (hc : ∀ j b X, adjAct (C j) (leg b X) = leg b (adjAct (Q b (readSide b j)) X))
    (b : Bool) (T : Op (Config e × κ)) :
    trace ((∑ j, amplify (C j).act (P j)) * readLeg b T) =
      ∑ r, (law δ r : ℂ) * trace (amplify (Q b r).act ω * T) := by
  rw [sum_pairs_side b,Matrix.sum_mul,trace_sum]
  apply Finset.sum_congr rfl
  intro r _
  have he (t) : amplify (adjAct (C (pairIdx b r t))) (readLeg b T) =
      readLeg b (amplify (adjAct (Q b r)) T) := by
    apply block_ext
    intro i j
    have hs : readSide b (pairIdx b r t) = r := by cases b <;> rfl
    simp only [readLeg,block_amplify,hc,hs]
  rw [Matrix.sum_mul,trace_sum]
  simp_rw [amplify_dual (channel_dual (C _)),he]
  rw [← trace_sum,← Matrix.sum_mul,hp.marginal b r (amplify (adjAct (Q b r)) T) (fun i j => hq b r (TwoD.A.block T i j)),
    smul_mul_assoc,trace_smul,Complex.real_smul,amplify_dual (channel_dual (Q b r))]

theorem routed_state (hp : Routed g hn δ ω P) (hw : IsState ω)
    (C : JointIdx n → Channel (Config e × Config e) (Config e × Config e)) :
    IsState (∑ j, amplify (C j).act (P j)) := by
  refine ⟨Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun j _ => ?_),?_⟩
  · rw [wide_push]
    exact B.push_pos _ (hp.pos j).nonneg
  · rw [trace_sum]
    simp_rw [amplify_trace (channel_tp (C _))]
    rw [← trace_sum]
    exact (record_normalized hp hw).2

end TwoD.D
