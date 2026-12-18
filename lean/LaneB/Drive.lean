import LaneB.Compare
import LaneB.CutFlow
import LaneJ.Inputs
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


open TwoD.J
variable {a : Axes S} {h r k : ℕ} {A B : ℝ} {w : Removal} {D : Drive d}

theorem backwards_left {H : ℝ → Alg d} (hh : Continuous H) (t : ℝ) :
    HasDerivAt (fun u => (leftFlow H u)⁻¹) ((leftFlow H t)⁻¹ * (-H t)) t := by
  simp only [left_inv hh]
  exact right_deriv hh.neg t

theorem motion {H : ℝ → Alg d} (hh : Continuous H) (hs : ∀ t, (H t)ᴴ = -H t) :
    TwoD.J.Motion H (leftFlow H) := by
  refine ⟨left_zero _,?_,fun t _ => left_deriv hh t,?_⟩
  · intro t _
    exact ⟨(left_unitary hh hs t).2,(left_unitary hh hs t).1⟩
  · intro t _
    rw [← mul_neg]
    exact backwards_left hh t

theorem cutFlow {H J : ℝ → Alg d} (hh : Continuous H) (hj : Continuous J)
    (hp : D.path = fun t => (leftFlow H t)⁻¹ * leftFlow J t)
    (hl : ∀ t ∈ Set.Icc (0:ℝ) 1, pathH D t = similarity (leftFlow H t) (J t - H t))
    (ho : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ s ∈ D.radii t, ∀ z ∈ D.sites t s,
      dropped a h r k z.2 s z.1 w)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ s ∈ D.radii t, ∀ z ∈ D.sites t s,
      D.priceAt t s z ≤ B*Real.exp (-ask A*(s:ℝ))) :
    TwoD.J.CutFlow a h r k w A B ((leftFlow H 1)⁻¹*leftFlow J 1) D := by
  have he : D.path = leftFlow (relativeGen H J) := by
    funext u
    rw [hp]
    exact relative_flow hh hj u
  refine ⟨by rw [he,left_zero],by rw [hp],?_,?_,?_,ho,hb⟩
  · change IsUnit (rel (leftFlow H 1) (leftFlow J 1))
    rw [relative_flow hh hj]
    exact left_unit (relative_cont hh hj) _
  · intro t ht
    rw [he,hl t ht]
    exact left_deriv (relative_cont hh hj) t
  · intro t ht
    rw [he,hl t ht]
    exact backwards_left (relative_cont hh hj) t

theorem drive_flow {H : ℝ → Alg d} (hh : Continuous H)
    (hp : D.path = leftFlow H) (hl : ∀ t ∈ Set.Icc (0:ℝ) 1, pathH D t = H t)
    (ho : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ s ∈ D.radii t, ∀ z ∈ D.sites t s,
      dropped a h r k z.2 s z.1 w)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ s ∈ D.radii t, ∀ z ∈ D.sites t s,
      D.priceAt t s z ≤ B*Real.exp (-ask A*(s:ℝ))) :
    TwoD.J.CutFlow a h r k w A B (leftFlow H 1) D := by
  refine ⟨by rw [hp,left_zero],by rw [hp],left_unit hh _,?_,?_,ho,hb⟩ <;>
    intro t ht <;> rw [hp,hl t ht]
  · exact left_deriv hh _
  · exact backwards_left hh _


end TwoD.B
