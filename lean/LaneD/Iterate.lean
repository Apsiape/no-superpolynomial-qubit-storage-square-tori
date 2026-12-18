import LaneD.Readout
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

variable {P : Propagator ι}

theorem register_induction (hp : Physical P) (hT : 0 ≤ T)
    (hb : Branches N P T ε) (E : Channel Bit ι) (R : Channel ι Bit)
    (hk : k < N) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ k*(T/N) ∧ ∃ X : Op (ι × Outputs k), IsState X ∧
      Overlaps (readout P T a R X) (score E (P T 0) R - k*ε) := by
  induction k with
  | zero =>
    obtain ⟨X,hx,hs⟩ := initial_register E P T R
    refine ⟨0,le_rfl,by simp,X,hx,?_⟩
    simpa only [Nat.cast_zero,zero_mul,sub_zero] using hs
  | succ k ih =>
    obtain ⟨a,ha,ha',X,hx,hs⟩ := ih (by omega)
    let v := ((k+1:ℕ):ℝ)*(T/N)
    have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hv : v ≤ T := by
      unfold v
      apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk.le) (div_nonneg hT hn.le)).trans_eq
      exact mul_div_cancel₀ _ hn.ne'
    have hv' : T/N ≤ v-a := by
      unfold v
      rw [Nat.cast_add,Nat.cast_one]
      linarith only [ha']
    obtain ⟨t,ht,Y,hy,hs'⟩ := save_time hp ha hv (hb a v ha hv') hk.le hx hs
    refine ⟨t,ha.trans ht.1.le,ht.2.le,Y,hy,?_⟩
    rw [Nat.cast_succ,add_mul,one_mul,← sub_sub]
    exact hs'

theorem branch_extension (hp : Physical P) (hT : 0 ≤ T) (hN : 0 < N)
    (hε : 0 ≤ ε) (hb : Branches N P T ε) (E : Channel Bit ι) (R : Channel ι Bit) :
    Extension N (score E (P T 0) R) ε := by
  cases N with
  | zero => omega
  | succ k =>
    obtain ⟨a,ha,ha',X,hx,hs⟩ := register_induction hp hT hb E R (Nat.lt_succ_self k)
    have hv : a ≤ T := by
      have hn : 0 < ((k+1:ℕ):ℝ) := by positivity
      apply ha'.trans
      apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k))
        (div_nonneg hT hn.le)).trans_eq
      exact mul_div_cancel₀ _ hn.ne'
    obtain ⟨Q,hQ⟩ := read_channel hp ha hv R
    have hy : IsState (readout P T a R X) := by
      rw [readout,← hQ]
      exact wide_state Q hx
    apply close_register hy
    intro j
    apply le_trans _ (hs j)
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith only [hε]

end TwoD.D
