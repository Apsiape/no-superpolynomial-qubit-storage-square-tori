import LaneX.Insertion
import LaneX.Band
import LaneX.Complete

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


theorem presentation : Presentation := by
  intro L n h e g f i b u k H G T M D hr
  obtain ⟨Y,K,X,W,V,A,U,P,hb,ht,he⟩ := hr
  exact ⟨visible he.apart A V,model he.apart A V K X W,insert_of_exposed he V,
    model_marginals he.apart ht,verify_band he.apart A hb,verify_four he.apart A hb⟩

theorem trials : Trials := trials_of_presentation presentation

theorem construction : Construction := construct_of_trials trials

end TwoD.X
