import LaneD.GoodPatches
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

open Real
variable {L : ℕ} {e : Sites (Torus L)} {d₀ Z : ℕ} {r J β : ℝ} {g : Interaction e}
  {P : Finset (Torus L)} {a c : Fin g.count → Bool} {D : Finset (Fin g.count)}
  {x : Torus L} {n : ℕ} {s : ℝ} {b : Bounds} {F : Tests e} {conv : Convention}
  {ρ : Op (Config e × κ)} {C : ℝ}

def shortTime (b : Bounds) := min (1/4) (s₀ b)

theorem shortTime_pos (b : Bounds) : 0 < shortTime b :=
  lt_min (by norm_num) (s₀_pos b)

def PatchInterval (R w q : ℝ) (b : Bounds) (β : ℝ) (g : Interaction e)
    (P : Propagator (Config e)) (a v : ℝ) : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] [Nonempty κ],
    Fintype.card κ ≤ 2^(L^2) → ∀ X : Op (Config e × κ), IsState X →
    ∃ (t : ℝ) (U : Alg e) (ρ : Op (Config e × κ)),
      t ∈ Ioo a v ∧ U ∈ unitary (Alg e) ∧ ρ.PosDef ∧ trace ρ = 1 ∧
      Within (2 * regWeight (Torus L)) (conjugateC (liftR κ Uᴴ) ρ) (amplify (P t a) X) ∧
      GoodPatches R w q (shortTime b) b β g ρ

/-- Uniform choice of a time power. The threshold may depend on the contact.
All allowed cuts use the same matrix, rotation and time. -/
theorem interval_patches (b : Bounds) {β D R q : ℝ} (hβ : 0 < β) (hD : 0 < D)
    (hR : 0 ≤ R) (hq : 0 < q) (r : ℝ) :
    ∃ p : ℝ, 0 < p ∧ ∀ (conv : Convention) (c : ℝ), 0 < c →
      ∀ᶠ N : ℕ in atTop, ∀ {L d₀ Z : ℕ} {e : Sites (Torus L)} {g : Interaction e}
        {M : Path (Config e)} {P : Propagator (Config e)}
        {μ : ℝ → Measure (Rotations (energy g))} {J w T a v : ℝ},
        N = L^2 → Sheet d₀ r J Z g → Bounded b β g → Averaged conv c β (energy g) M P μ →
        1 ≤ w → (N:ℝ) ≤ exp w → w ≤ D*log N → (N:ℝ)^p ≤ T →
        0 ≤ a → T/N ≤ v-a → PatchInterval R w q b β g P a v := by
  let s := shortTime b
  have hs : 0 < s := shortTime_pos _
  have hs' : s ≤ s₀ b := min_le_right _ _
  have hu : s ≤ 1/4 := min_le_left _ _
  obtain ⟨A,hA,ha⟩ := simultaneous b hs hs' hu hR hq r
  obtain ⟨p,hp,hp'⟩ := time_exponent hD hA
  refine ⟨p,hp,fun conv c hc => ?_⟩
  obtain ⟨C,hC,hrec⟩ := recovery b hβ conv hs hu hs'
  let B := 8*budgetCoeff b / (π*c)
  have hB : 0 < B := by have := budgetCoeff_pos b;unfold B;positivity
  filter_upwards [eventually_ge_atTop 1,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop C),tendsto_natCast_atTop_atTop.eventually (hp' B hB)] with N hn hCN htime
  intro L d₀ Z e g M P μ J w T a v he hh hb hav hw hex hlog hT ha' hl κ _ _ _ hd X hx
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hn)
  have hT' := (Real.rpow_pos_of_pos hN p).trans_le hT
  have hv := sub_pos.mp ((div_pos hT' hN).trans_le hl)
  have hsize : Fintype.card (Torus L) = N := (torus_size L).trans he.symm
  let _ : Nonempty (Torus L) := Fintype.card_pos_iff.mp (hsize.symm ▸ (show 0 < N from hn))
  obtain ⟨t,F,U,ρ,ht,hU,hρ,htr,hdist,hcost⟩ :=
    entropy_line hb hβ hc hav ha' hv (by rw [torus_size];exact hd) hx
  rw [hsize] at hcost
  have h1 := hcost.trans ((interval_cost hB.le hN hT' hl).trans (htime w T hlog hT))
  refine ⟨t,U,ρ,ht,hU,hρ,htr,hdist,?_⟩
  exact ha hh hb hβ hw (by rw [← he];exact hex) hrec hC (hCN.trans hex) hρ htr h1

end TwoD.D
