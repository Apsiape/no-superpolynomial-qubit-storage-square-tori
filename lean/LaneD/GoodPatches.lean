import LaneD.AmplitudeRate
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

def GoodPatches (R w q s : ℝ) (b : Bounds) (β : ℝ)
    (g : Interaction e) (ρ : Op (Config e × κ)) : Prop :=
  ∀ (D : Finset (Fin g.count)) (a c : Fin g.count → Bool) (P : Finset (Torus L))
    (x : Torus L) (n : ℕ), CutSet g D a c → Divides (prune g a) P →
    n ≤ L → P ⊆ sq x n → (D.card:ℝ) ≤ R*w → (n:ℝ) ≤ R*w →
    let G₀ := G 1 (cutBase β g a)
    ∃ Y : Op (Config e × κ), Outside (d := e) P Y ∧
      hs (liftR κ G₀ * Y) ≤ pairWall b s D.card ∧
      hs (powM ρ (1/2) - liftR κ (pairU β g a c) * (liftR κ G₀ * Y) *
        liftR κ (pairF β g a c)) ≤ exp (-q*w)

theorem torus_size (L : ℕ) : Fintype.card (Torus L) = L^2 := by
  simp only [Torus,Fintype.card_prod,Fintype.card_fin,pow_two]

theorem simultaneous (b : Bounds) {s R q : ℝ} (hs : 0 < s) (hs' : s ≤ s₀ b)
    (hu : s ≤ 1/4) (hR : 0 ≤ R) (hq : 0 < q) (r : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {L d₀ Z : ℕ} {e : Sites (Torus L)} {g : Interaction e}
      {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] {ρ : Op (Config e × κ)}
      {β J w C : ℝ} {conv : Convention} {F : Tests e},
      Sheet d₀ r J Z g → Bounded b β g → 0 < β → 1 ≤ w → ((L^2:ℕ):ℝ) ≤ exp w →
      Recovery b β conv s C → 0 < C → C ≤ exp w → ρ.PosDef → trace ρ = 1 →
      lineCost conv β (energy g) F ρ ≤ exp (-A*w) → GoodPatches R w q s b β g ρ := by
  obtain ⟨A,hA,ha⟩ := price_rate b hR hs hu ⌈r⌉₊ hq
  refine ⟨A,hA,?_⟩
  intro L d₀ Z e g κ _ _ _ ρ β J w C conv F hh hb hβ hw hL hr hC hC' hρ ht hc D a c P x n hD hd hn hp hm hn'
  have hl : ((sq x n).card:ℝ) ≤ exp w := (Nat.cast_le.mpr
    ((Finset.card_le_univ _).trans (torus_size L).le)).trans hL
  let u : Sizes R := ⟨w,D.card,n,(sq x n).card,hw,hm,hn',hl⟩
  have h := ha u hC.le hC' (lineCost_nn (energy_hermitian g) hβ conv F ρ) hc
  obtain ⟨Y,hY,hnorm,he⟩ := patch_estimate hh hb hβ hD hd hn hs hs' hu hp hr hC F hρ ht
  exact ⟨Y,hY,hnorm,he.trans h⟩

theorem interval_cost {T a v C N : ℝ} (hC : 0 ≤ C) (hN : 0 < N) (hT : 0 < T)
    (hl : T/N ≤ v-a) :
    C*N/(v-a) ≤ C*N^2/T := by
  apply le_trans (b := C*N/(T/N))
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity) hl
  · exact le_of_eq (by field_simp)

end TwoD.D
