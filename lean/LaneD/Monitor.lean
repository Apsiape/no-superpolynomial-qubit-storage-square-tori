import LaneD.Register
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {k N : ℕ} {δ ε T a v : ℝ}
variable {τ υ : Type} [Fintype τ] [DecidableEq τ] [Fintype υ] [DecidableEq υ]

theorem basis_hc (q : ι ≃ κ) {X : Op κ} (hx : HC X) : HC (inBasis q X) := by
  apply hc_bounds
  · have hp := (hc_pos (hc_neg hx)).posSemidef.submatrix q
    rw [sub_neg_eq_add] at hp
    rw [← inBasis_one q]
    exact hp
  have hp := (hc_pos hx).posSemidef.submatrix q
  rw [← inBasis_one q]
  exact hp

theorem basis_state (q : ι ≃ κ) {X : Op κ} (hx : IsState X) : IsState (inBasis q X) :=
  ⟨hx.1.submatrix q,(basis_trace_eq q X).trans hx.2⟩

theorem read_hc (b : Bool) {X : Op (ι × κ)} (hx : HC X) : HC (readLeg b X) := by
  let q : ((ι × ι) × κ) ≃ (ι × (ι × κ)) := Equiv.prodAssoc _ _ _
  have hm : HC (external ι X) := ⟨external_herm hx.1,(external_norm _).trans hx.2⟩
  cases b
  · let p := ((Equiv.prodComm ι ι).prodCongr (Equiv.refl κ)).trans q
    have he : readLeg false X = inBasis p (external ι X) := by
      ext ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩
      exact mul_comm (X (a,i) (c,j)) ((1 : Op ι) b d)
    rw [he]
    exact basis_hc _ hm
  exact basis_hc q hm

theorem bell_hc : HC bell :=
  hc_bounds _ (Matrix.PosSemidef.one.add bell_psd) bell_le

theorem bell_state : IsState bell := by
  refine ⟨bell_psd,?_⟩
  norm_num [trace,Fintype.sum_prod_type,Bit,Fin.sum_univ_two,bell]

theorem monitor_hc (j : Fin (k+1)) : HC (monitor j) := by
  induction k with
  | zero =>
    rw [show j = 0 by omega,monitor_empty]
    exact basis_hc _ bell_hc
  | succ k ih =>
    suffices HC (inBasis (stack Bit k) (monitor j)) by
      rw [← inBasis_back (stack Bit k).symm (monitor j)]
      exact basis_hc _ this
    cases j using Fin.cases with
    | zero =>
      rw [monitor_live]
      exact read_hc _ (ih 0)
    | succ i =>
      rw [monitor_saved]
      exact read_hc _ (ih i)

end TwoD.D
