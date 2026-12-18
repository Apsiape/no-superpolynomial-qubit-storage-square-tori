import LaneD.SaveStep
import LaneD.Positive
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

def readout (P : Propagator ι) (T a : ℝ) (R : Channel ι Bit) (X : Op (ι × κ)) :=
  amplify (R.act ∘ (P T a)) X

theorem ref_basis (q : τ ≃ υ) (f : Op ι → Op κ) (X : Op (ι × υ)) :
    amplify f (inBasis ((Equiv.refl ι).prodCongr q) X) =
      inBasis ((Equiv.refl κ).prodCongr q) (amplify f X) := rfl

theorem initial_register (E : Channel Bit ι) (P : Propagator ι) (T : ℝ) (R : Channel ι Bit) :
    ∃ X : Op (ι × Outputs 0), IsState X ∧
      Overlaps (readout P T 0 R X) (score E (P T 0) R) := by
  refine ⟨_,basis_state ((Equiv.refl ι).prodCongr emptyReg) (wide_state E bell_state),?_⟩
  intro j
  rw [show j = 0 by omega,monitor_empty,readout,ref_basis,← inBasis_mul,basis_trace_eq,
    trace_mul_comm,score]
  exact le_rfl

structure Physical (P : Propagator ι) : Prop where
  channels : ∀ {a v : ℝ}, 0 ≤ a → a ≤ v → ∃ E : Channel ι ι, E.act = ⇑(P v a)
  join : ∀ {a t v : ℝ}, 0 ≤ a → a ≤ t → t ≤ v → P v a = P v t * P t a

variable {P : Propagator ι} {R : Channel ι Bit}

theorem read_channel (hp : Physical P) (ha : 0 ≤ a) (ht : a ≤ T) (R : Channel ι Bit) :
    ∃ Q : Channel ι Bit, Q.act = R.act ∘ P T a := by
  obtain ⟨E,he⟩ := hp.channels ha ht
  obtain ⟨Q,hq,_⟩ := channel_links E R
  exact ⟨Q,by rw [← he]; exact funext hq⟩

theorem save_time (hp : Physical P) (ha : 0 ≤ a) (hv : v ≤ T)
    (hb : BranchInterval N ε P a v) (hk : k+1 ≤ N)
    {X : Op (ι × Outputs k)} (hx : IsState X) {s : ℝ} (hs : Overlaps (readout P T a R X) s) :
    ∃ t ∈ Ioo a v, ∃ Y : Op (ι × Outputs (k+1)), IsState Y ∧
      Overlaps (readout P T t R Y) (s-ε) := by
  have hc : Fintype.card (Outputs k) ≤ 2^N := by
    simp only [Outputs,Bit,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) hk
  obtain ⟨t,ht,hX⟩ := hb _ hc X hx
  have ht' := ht.2.le.trans hv
  obtain ⟨Q,hQ⟩ := read_channel hp (ha.trans ht.1.le) ht' R
  have he : readout P T a R X = amplify Q.act (amplify (P t a) X) := by
    rw [readout,hp.join ha ht.1.le ht',hQ]
    rfl
  rw [he] at hs
  obtain ⟨Y,hy,hs'⟩ := save_step hX Q hs
  rw [hQ] at hs'
  exact ⟨t,ht,Y,hy,hs'⟩

end TwoD.D
