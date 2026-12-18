import LaneX.Join
import LaneB.RecoveryInputs

noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.X
open TwoD.B TwoD.J

set_option linter.unusedSectionVars false

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {F : Interaction e}
variable {d₀ z m : ℕ} {r J β C c A B H Q q : ℝ} {t : PerRates}

theorem island_part (hi : IslandRecovery_statement) : IslandsPart := by
  intro d₀ r J z β hβ m
  obtain ⟨C₁,c₁,n₁,hc₁,h⟩ := hi d₀ r J z β hβ m
  refine ⟨C₁,c₁,hc₁,fun C c hC hc hc' => ⟨n₁,?_⟩⟩
  filter_upwards [h C c hC hc hc'] with u hu
  exact fun _ => hu

theorem correction_part (hc : CorrectionRecovery_statement) : CorrectionPart := by
  intro d₀ r J z β hβ
  refine ⟨1,le_rfl,fun H hH => ?_⟩
  obtain ⟨Q,q,n₁,hQ,hq,h⟩ := hc H hH
  refine ⟨Q,q,hQ,hq,n₁,?_⟩
  filter_upwards [h] with u hu
  exact fun _ L hL n g e _ _ f ho _ => hu L hL n g e f ho

end TwoD.X
