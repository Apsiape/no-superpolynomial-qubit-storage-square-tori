import LaneB.Islands
import LaneJ.Inputs

open Filter
namespace TwoD.B

def IslandRecovery_statement : Prop :=
  ∀ (d₀ : ℕ) (r J : ℝ) (z : ℕ) (β : ℝ), 0 < β → ∀ m : ℕ,
  ∃ (C₁ c₁ : ℝ) (n₁ : ℕ), 0 < c₁ ∧ ∀ C c : ℝ, C₁ ≤ C → 0 < c → c ≤ c₁ →
  ∀ᶠ h : ℕ in atTop, ∀ L : ℕ, n₁*h ≤ L → ∀ (e : Sites (Torus L)) (F : Interaction e),
    Sheet d₀ r J z F → annuli h m (G β (energy F)) (sweepConst d₀ r J z β) C c

def CorrectionRecovery_statement : Prop :=
  ∀ H : ℝ, 1 ≤ H → ∃ (Q q : ℝ) (n₁ : ℕ), 0 ≤ Q ∧ 0 < q ∧
  ∀ᶠ h : ℕ in atTop, ∀ L : ℕ, n₁*h ≤ L → ∀ (n : ℕ) (g : TwoD.J.Mesh L n h)
    (e : Sites (Torus L)) (f : TwoD.J.Frame e n), (∀ i, f.ringSet i ⊆ (TwoD.J.interiors g)ᶜ) →
    ∀ i b r, 54*h ≤ r → r ≤ 66*h → TwoD.J.Layout (TwoD.J.chart g f i) h r (TwoD.J.junctionWidth h) →
    TwoD.J.Correction g f i b r (TwoD.J.junctionWidth h) H
      (TwoD.J.correctionErr Q q (TwoD.J.junctionWidth h))

end TwoD.B
