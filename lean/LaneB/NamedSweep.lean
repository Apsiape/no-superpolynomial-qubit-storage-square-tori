import LaneB.Sweep
import LaneJ.Inputs
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}

variable {d₀ z : ℕ} {r J β : ℝ} {H : Interaction e}

def sweepConst (d₀ : ℕ) (r J : ℝ) (z : ℕ) (β : ℝ) :=
  sweepC (boxBounds 2 d₀ r J z β) ⌈r⌉₊

set_option maxHeartbeats 600000 in
theorem named_sweep (hβ : 0 < β) (hh : Sheet d₀ r J z H)
    (F : Tests e) {X : Alg e} (hx : HC X) (x : Torus L) (s : ℕ) (hs : s ≤ L) :
    let W := G β (energy H)
    let C := sweepConst d₀ r J z β
    ∃ Y, HC Y ∧ Supported e (sq x s)ᶜ Y ∧ rightNorm W (X-Y) ≤
      C * volume L * Real.exp (C*(s+1)) * (grad F W X)^(theta d₀ r J z β) := by
  let h := H
  have hv0 : TwoD.J.volume L = vol (Torus L) := by simp [TwoD.J.volume,vol,Torus,pow_two]
  dsimp only
  rw [hv0]
  let b := boxBounds 2 d₀ r J z β
  let R := ⌈r⌉₊
  let C := sweepC b R
  have hc : 0 < C := one_pos.trans_le (le_max_left _ _)
  let := config_ne e
  let W := G β (energy h)
  let t := sq x s
  have ht : TwoD.B.Initial x s t := ⟨Finset.Subset.refl _,fun _ _ _ hz _ => hz⟩
  have hw : trace (Wᴴ*W) = 1 := by
    rw [(G_pd (energy_hermitian h) β).isHermitian.eq,G_sq (energy_hermitian h),
      trace_gibbs (energy_hermitian h)]
  have hg := grad_nonneg F W X
  refine ⟨expect W (swept t X),pull_HC _ (expect_one W hw).le (swept_hc t hx),
    swept_support W X t,?_⟩
  have he := expect_contract W W hw (liftR (Config e) X - swept t X)
  rw [expect_sub,expect_lift W X hw] at he
  apply he.trans
  apply (sweep_steps hh (sheet_bounded hβ hh) ht hs F hx).trans
  have hm : (t.card:ℝ) ≤ vol (Torus L) := Nat.cast_le.mpr (Finset.card_le_univ _)
  have hf : sweepFactor b ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hp : weightCost b * perimeterRate b R ≤ C :=
    (le_max_left _ _).trans (le_max_right _ _)
  have ha : weightCost b * (perimeterRate b R * s) ≤ C*(s+1) := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (by linarith) hc.le)
  change t.card * stepCost b R s (grad F W X) ≤
    C * vol (Torus L) * Real.exp (C*(s+1)) * (grad F W X)^(alpha b / 2)
  unfold stepCost
  rw [← mul_assoc,← mul_assoc]
  have hv : 0 ≤ vol (Torus L) := Nat.cast_nonneg _
  rw [show C * vol (Torus L) * Real.exp (C*(s+1)) =
    vol (Torus L)*Real.exp (C*(s+1))*C by ring]
  have := sweepFactor_nn b
  gcongr




end TwoD.B
