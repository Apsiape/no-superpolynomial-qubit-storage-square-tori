import LaneB.RescaleBand
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
set_option linter.unusedSectionVars false
open TwoD.J
variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L h r k n : ℕ} {e : Sites (Torus L)} {a : Axes (Torus L)} {o : Torus L}
  {H : ℝ}

variable {Z : Finset (Torus L)} {v : TwoD.J.Visible} {m : BandModel e Z v}

theorem rebased_form {t c : ℝ} (hf : BandForm a o h r k H m) (hc : 0 < c)
    (ht : energy (stripped m.interaction) = energy m.interaction + t • 1) :
    BandForm a o h r k H (rebased m t c) := by
  have hd := (hf.faithful _ (Or.inr (Or.inr (Or.inr rfl)))).isUnit
  refine ⟨hf.inhabited,prune_sheet hf.localK _,hf.sectors,⟨?_,?_⟩,hf.left,⟨?_,?_⟩,
    ?_,?_,rebased_gram hf,hf.pos.smul (show 0 ≤ shiftFactor t c by unfold shiftFactor; positivity)⟩
  · exact hf.isolated.1.add (Matrix.isHermitian_one.smul (show IsSelfAdjoint t by simp [IsSelfAdjoint]))
  · exact (shift_sheet hf t).trans ht.symm
  · rw [rebased_right]
    exact hf.right.1.smul hc
  · rw [rebased_right]
    intro X hx
    exact (hf.right.2 X hx).smul_left _
  · intro D hD
    obtain ⟨E,hE,rfl⟩ := rebased_choices hD
    exact (hf.faithful E hE).smul hc
  · rw [rebased_trace,scale_inverse hd hc,norm_smul,norm_smul,Real.norm_of_nonneg hc.le,
      Real.norm_of_nonneg (inv_pos.mpr hc).le,mul_mul_mul_comm,mul_inv_cancel₀ hc.ne',one_mul]
    exact hf.condition

def scaleClean (m : BandModel e Z v) :=
  cleanTerms m.interaction ∧ ‖fillExit v (Dr m)‖ = 1

theorem clean_reduction (hf : BandForm a o h r k H m) (hj : jointTests a (8*H) m) {δ : ℝ}
    (hclean : ∀ (u : TwoD.J.Visible) (M : BandModel e Z u), BandForm a o h r k H M →
      jointTests a (8*H) M → scaleClean M → TwoD.J.Correct u δ) : TwoD.J.Correct v δ := by
  let _ : Nonempty (Fin v.j) := ⟨⟨0,hf.inhabited.1⟩⟩
  let _ : Nonempty (Fin v.z) := ⟨⟨0,hf.inhabited.2.1⟩⟩
  let _ : Nonempty (Fin v.y) := ⟨⟨0,hf.inhabited.2.2⟩⟩
  obtain ⟨t,ht⟩ := strip_shift m.interaction
  have hd := (hf.faithful _ (Or.inr (Or.inr (Or.inr rfl)))).isUnit
  have hp := norm_pos_iff.mpr hd.ne_zero
  let c := ‖fillExit v (Dr m)‖⁻¹
  have hc : 0 < c := inv_pos.mpr hp
  apply correct_unscale (t := shiftFactor t c) (by unfold shiftFactor; positivity)
  apply hclean _ (rebased m t c) (rebased_form hf hc ht) (rescale_tests hc hj)
  refine ⟨stripped_clean _,?_⟩
  rw [rebased_trace,norm_smul,Real.norm_of_nonneg hc.le]
  exact inv_mul_cancel₀ hp.ne'

end TwoD.B

