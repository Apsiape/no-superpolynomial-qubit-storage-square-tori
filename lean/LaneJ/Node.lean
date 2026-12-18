import LaneJ.Moments

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {s t u v : Finset S} {A B X Y : Alg d}

open Real
set_option maxHeartbeats 900000
variable {k m i : ℕ} {a c u z₀ : ℝ}
variable {C : ℝ} {V : Alg d} {t : ℕ → Finset S}


def earlyWin (C : ℝ) (k : ℕ) (early : Prop) : ℝ :=
  if early then winPay C k else 1 - exp (-(k:ℝ))

def fee (k : ℕ) (early : Prop) : ℝ :=
  if early then 1 else exp (-(k:ℝ))

structure Decomposition (t : ℕ → Finset S) (V : Alg d) (C : ℝ) (k : ℕ)
    (early : Prop) (m : ℕ) (P : ℕ → Alg d) : Prop where
  letters : ∀ i, Letter (t i) (P i)
  total : earlyWin C k early • (V*Vᴴ) +
    ∑ i ∈ Finset.range (m+1), payFail (fee k early) m P i = 1
  slow : early → moment (slowRate C k) k m (payFail (fee k early) m P) ≤ 1
  cross : early → moment fastRate k m (payFail (fee k early) m P) ≤ exp k • (1:Alg d)
  fast : ¬early → moment fastRate k m (payFail (fee k early) m P) ≤ 1

structure ExpansionAt (t : ℕ → Finset S) (M : Alg d) (C : ℝ) (k : ℕ) : Prop where
  terms : ∃ (m : ℕ) (Z : ℕ → Alg d),
    (∀ i, Supported d (t i) (Z i)) ∧ (∀ i, (Z i).IsHermitian) ∧
    (∀ i, ‖Z i‖ ≤ exp (C*(k:ℝ)-4*((k:ℝ)+i))) ∧ (∑ i ∈ Finset.range (m+1), Z i) = M

def TrialReady (t : ℕ → Finset S) (V : Alg d) (C : ℝ) (k : ℕ) (early : Prop) :=
  (early → IsUnit V ∧ ‖V⁻¹‖ ≤ exp (C*k) ∧ ExpansionAt t (V*Vᴴ) C k) ∧
  (¬early → ExpansionAt t (V*Vᴴ-1) (-4) k)

theorem win_nonneg (C : ℝ) (k : ℕ) (early : Prop) : 0 ≤ earlyWin C k early := by
  unfold earlyWin
  split
  · exact (exp_pos _).le
  · exact sub_nonneg.mpr (exp_le_one_iff.mpr (by simp))

theorem fee_pos (k : ℕ) (early : Prop) : 0 < fee k early := by
  unfold fee
  split <;> positivity

theorem split_at {early : Prop} (h : TrialReady t V C k early) (hc : 0 ≤ C) (hk : 16 ≤ k) :
    ∃ (m : ℕ) (P : ℕ → Alg d), Decomposition t V C k early m P := by
  by_cases he : early
  · obtain ⟨hi,hu,⟨m,Z,hs,hh,hz,ht⟩⟩ := h.1 he
    have hf := win_floor hi hu
    have hw : 4 ≤ winExponent C := by unfold winExponent; linarith
    have hp : C+4 ≤ winExponent C := by unfold winExponent; linarith
    obtain ⟨P,hP,hb,hsum⟩ := subtraction (m := m)
      (show 0 ≤ winPay C k from (exp_pos _).le) zero_lt_one t Z hs hh
      (fun i => price_early (by omega) hw hp (hz i))
    rw [ht,one_smul] at hsum
    have htot : winPay C k • (V*Vᴴ) + ∑ i ∈ Finset.range (m+1), payFail 1 m P i = 1 := by
      rw [hsum]; abel
    refine ⟨m,P,hP,?_,fun _ => ?_,fun _ => ?_,fun h => (h he).elim⟩
    · simpa only [fee,earlyWin,ite_eq_left he] using htot
    · rw [fee,ite_eq_left he]
      exact moment_slow hb hc (by omega) ((add_le_add hf le_rfl).trans htot.le)
    · rw [fee,ite_eq_left he]
      exact moment_cross hb hk
  · obtain ⟨m,Z,hs,hh,hz,ht⟩ := (h.2 he).terms
    have hp := win_nonneg C k early
    rw [earlyWin,ite_eq_right he] at hp
    obtain ⟨P,hP,hb,hsum⟩ := subtraction (m := m)
      hp (exp_pos (-(k:ℝ))) t Z hs hh (fun i => price_late (by omega) (hz i))
    refine ⟨m,P,hP,?_,fun h => (he h).elim,fun h => (he h).elim,fun _ => ?_⟩
    · rw [earlyWin,fee,ite_eq_right he,ite_eq_right he,hsum,ht,smul_sub]
      module
    · rw [fee,ite_eq_right he]
      exact moment_fast hb hk

end TwoD.J
