import LaneB.DropEnds
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {L h r k : ℕ} {e : Sites (Torus L)} {Z : Finset (Torus L)}
  {v : TwoD.J.Visible} {a : Axes (Torus L)} {m : BandModel e Z v}
  {H : ℝ} {o : Torus L}

def WindowTests (π : Alg e →L[ℂ] Op ι) (D : Op ι) (H : ℝ) :=
  ∀ x : Torus L, ∀ j : ℕ, Admissible π D (ballOn {x} j)
    (Real.exp (2*H) * Real.exp ((2*H)*j))

theorem window_tests {D : VisibleOp v} (ht : jointTests a H m) (hd : fourChoices m D)
    (hz : Z ⊆ a.active)
    {X : ExtendedOp e v} (hu : IsUnit X) (hg : zGram X = fullWeight m D) :
    WindowTests (e := e) (bothSides (Fin v.j) (Fin v.y)) X H := by
  intro x j U hU hs
  apply (full_weight_bound ht hd hz hu hg x j hs).trans
  rw [mul_add,mul_one,Real.exp_add,mul_comm (Real.exp _)]
  exact mul_le_of_le_one_right (by positivity) (unitary_bound hU)

theorem joint_windows (hf : BandForm a o h r k H m) (ht : jointTests a (8*H) m)
    (hz : Z ⊆ a.active) :
    WindowTests (e := e) (bothSides (Fin v.j) (Fin v.y)) (paddedRight m*paddedLeft m) (8*H) ∧
    WindowTests (e := e) (bothSides (Fin v.j) (Fin v.y)) (paddedTrace m*paddedLeft m) (8*H) ∧
    WindowTests (e := e) (external (Fin v.j)) (external (Fin v.j) (bandY m)*bandP m) (8*H) ∧
    WindowTests (e := e) (liftC (Fin v.y)) (bandW m) (8*H) ∧
    WindowTests (e := e) (ContinuousLinearMap.id ℂ (Alg e)) (bandY m) (8*H) := by
  let _ : Nonempty (Fin v.j) := ⟨⟨0,hf.inhabited.1⟩⟩
  let _ : Nonempty (Fin v.y) := ⟨⟨0,hf.inhabited.2.2⟩⟩
  obtain ⟨hp,hw,hy⟩ := band_pd hf
  have hl : IsUnit (paddedLeft m) := lift_unit hp.isUnit
  have hr : IsUnit (paddedRight m) := surround_unit hw.isUnit
  have hu : IsUnit (paddedTrace m) := lift_unit (external_unit hy.isUnit)
  have h1 := window_tests ht (Or.inl rfl) hz (hr.mul hl) (padded_joint hf).1
  have h2 := window_tests ht (Or.inr (Or.inl rfl)) hz (hu.mul hl) (padded_joint hf).2
  have h3 := window_tests ht (Or.inr (Or.inr (Or.inl rfl))) hz hr (padded_right hf)
  have h4 := window_tests ht (Or.inr (Or.inr (Or.inr rfl))) hz hu (padded_trace hf)
  refine ⟨h1,h2,?_,fun x j => admissible_forget hw.isUnit (h3 x j),?_⟩
  · intro x j
    apply admissible_drop (κ := Fin v.y)
    rw [lift_mul]
    exact h2 x j
  · intro x j
    apply admissible_plain (κ := Fin v.y)
    apply admissible_forget (τ := Fin v.j) (lift_unit hy.isUnit)
    rw [surround_lift]
    exact h4 x j


end TwoD.B
