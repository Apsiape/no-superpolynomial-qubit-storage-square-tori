import LaneX.RecoverTests
import LaneX.Model

noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.X
open TwoD.B
open TwoD.J (Mesh Slots doubled drawn route layers original)

set_option linter.unusedSectionVars false

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {F : Interaction e}
variable {d₀ z m : ℕ} {r J β C c A B H Q q : ℝ} {t : PerRates}

set_option maxHeartbeats 480000


open TwoD.J (quad vertex retained Insertion)
variable {Z Y : Finset (Torus L)} {P : Alg (doubled e)} {A G W U : Alg e}
variable {i : Torus n} {f : TwoD.J.Frame e n} {b : Bool}

theorem insert_of_exposed (he : Exposed g f i b Z Y G W A U P) (V : Alg e) :
    Insertion g f i b G W (visible he.apart A V) := by
  refine ⟨he.positive.posSemidef.submatrix (split3 e he.apart),?_⟩
  intro R l u _ _ hr
  obtain ⟨O,hO,ho,hn⟩ := two_views he.apart he.central he.inside he.bridge he.actual
    (l := l) (u := u) (R := R) hr
  refine output_of_views he.patch (amp_pos (vis e U) hO) ?_ ?_
  · intro T ht
    have hc : Commute (wire e (vertex g i) T) (vis e U) :=
      commute_of (wire_layers ht _) (wire_layers he.gate ∅)
        (disjoint_layers (retained_misses g i b))
    rw [quad_action,vis,quad_unitary (wire_rotation ∅ he.unitary) hc,ho,retained_swap ht,
      retained_weight he ht]
  · intro T ht
    rw [quad_action O,← map_mul (vis e),other_weight he ht]
    exact hn (T*U)

end TwoD.X
