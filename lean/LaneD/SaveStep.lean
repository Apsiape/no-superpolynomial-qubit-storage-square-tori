import LaneD.SaveChannel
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

def Overlaps (Y : Op (Bit × Outputs k)) (s : ℝ) :=
  ∀ j, s ≤ (trace (Y * monitor j)).re

variable {s : ℝ} {X : Op (ι × Outputs k)} {Q : Channel ι Bit}
  {C : Channel (ι × ι) (ι × Bit)} {W : PairState ι (Outputs k)}

def save (C : Channel (ι × ι) (ι × Bit)) (W : PairState ι (Outputs k)) :=
  inBasis (stack ι k).symm (amplify C.act W)

theorem save_test (hc : Saves Q C) (hw : BothClose ε W X)
    (hx : Overlaps (amplify Q.act X) s) {j : Fin (k+2)} {i : Fin (k+1)} {b : Bool}
    (he : inBasis (stack Bit k) (monitor j) = readLeg b (monitor i)) :
    s-ε ≤ (trace (amplify Q.act (save C W) * monitor j)).re := by
  rw [amplify_dual (channel_dual Q),save,basis_dual,Equiv.symm_symm,
    amplify_dual (channel_dual C),saved_pull hc he]
  have hh := hx i
  rw [amplify_dual (channel_dual Q)] at hh
  have hd := (abs_le.mp (hw b _ (wide_hc Q (monitor_hc i)))).1
  exact sub_le_iff_le_add.mpr (hh.trans (by linarith only [hd]))

theorem save_step (hp : CanSplit ε X) (Q : Channel ι Bit)
    (hx : Overlaps (amplify Q.act X) s) :
    ∃ Y : Op (ι × Outputs (k+1)), IsState Y ∧ Overlaps (amplify Q.act Y) (s-ε) := by
  obtain ⟨W,hs,hw⟩ := hp
  obtain ⟨C,hc⟩ := save_channel Q
  refine ⟨save C W,basis_state _ (wide_state C hs),?_⟩
  intro j
  cases j using Fin.cases with
  | zero => exact save_test hc hw hx monitor_live
  | succ j => exact save_test hc hw hx (monitor_saved j)

theorem close_register {Y : Op (Bit × Outputs k)} (hy : IsState Y)
    (hs : Overlaps Y (s-(↑(k+1:ℕ):ℝ)*ε)) : Extension (k+1) s ε := by
  obtain ⟨hp,ht⟩ := basis_state (pack k).symm hy
  refine ⟨_,hp,ht,fun j => ?_⟩
  rw [trace_mul_comm,basis_dual,Equiv.symm_symm]
  exact hs j

end TwoD.D
