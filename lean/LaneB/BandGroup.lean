import LaneB.BandCenter
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}

variable {Z : Finset (Torus L)} {v : TwoD.J.Visible}

theorem pair_center {s t : Finset (Torus L)} (m : BandModel e Z v) (hs : s ⊆ Z) (ht : t ⊆ Z)
    (hst : Disjoint s t) {A : VisibleOp v} {b : ℝ} (hb : 0 ≤ b)
    (hu : ∀ U : Alg e, U ∈ unitary (Alg e) → Supported e s U → orderBox A b (amp (bandLift m U) A))
    (hv : ∀ U : Alg e, U ∈ unitary (Alg e) → Supported e t U → orderBox A b (amp (bandLift m U) A)) :
    ∃ Y, orderBox A (b*b) Y ∧ ∀ X, Supported e (s ∪ t) X → Commute (bandLift m X) Y := by
  let F : Set (VisibleOp v) := {R | ∃ U V : Alg e,
    U ∈ unitary (Alg e) ∧ Supported e s U ∧ V ∈ unitary (Alg e) ∧ Supported e t V ∧
      R = bandLift m U * bandLift m V}
  have hi : 1 ∈ F := ⟨1,1,one_mem _,support_one e _,one_mem _,support_one e _,
    by rw [bandLift_one,one_mul]⟩
  have hU : ∀ U ∈ F, U ∈ unitary (VisibleOp v) := by
    rintro _ ⟨U,V,hU,h1,hV,h2,rfl⟩
    exact mul_mem (bandLift_unit m (supported_mono hs h1) hU) (bandLift_unit m (supported_mono ht h2) hV)
  have hM : ∀ U ∈ F, ∀ V ∈ F, U*V ∈ F := by
    rintro _ ⟨U,V,hU,h1,hV,h2,rfl⟩ _ ⟨W,X,hW,h3,hX,h4,rfl⟩
    refine ⟨U*W,V*X,mul_mem hU hW,support_pair h1 h3,mul_mem hV hX,support_pair h2 h4,?_⟩
    have h := (supported_prod _ _ _ _ h2 h3).2 hst.symm
    have hh := congrArg (bandLift m) h.eq
    rw [bandLift_mul m (supported_mono ht h2) (supported_mono hs h3),
      bandLift_mul m (supported_mono hs h3) (supported_mono ht h2)] at hh
    rw [bandLift_mul m (supported_mono hs h1) (supported_mono hs h3),
      bandLift_mul m (supported_mono ht h2) (supported_mono ht h4),mul_assoc,mul_assoc,
      ← mul_assoc (bandLift m V),hh,mul_assoc]
  have hO : ∀ U ∈ F, orderBox A (b*b) (amp U A) := by
    rintro _ ⟨U,V,hU,h1,hV,h2,rfl⟩
    exact box_join hb (hu U hU h1) (hv V hV h2)
  obtain ⟨Y,hY,hc⟩ := fixed_weight hi hU hM hO
  refine ⟨Y,hY,fun _ hx => band_comm m hs ht hst ?_ ?_ hx⟩
  · exact fun U hu hu' => hc _ ⟨U,1,hu,hu',one_mem _,support_one _ _,by rw [bandLift_one,mul_one]⟩
  · exact fun V hv hv' => hc _ ⟨1,V,one_mem _,support_one _ _,hv,hv',by rw [bandLift_one,one_mul]⟩


end TwoD.B
