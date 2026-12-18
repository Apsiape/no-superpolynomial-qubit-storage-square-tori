import LaneJ.FlagLimit

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {L n h d₀ z : ℕ} {g : Mesh L n h} {hn : 100 ∣ n} {d : Sites (Torus L)}
    {β C c D R δ N θ κ₀ : ℝ} {J r : ℝ} {f : Frame d n} {W X Y : Alg d} {t : PerRates}
set_option maxHeartbeats 1200000

/- An intermediate conclusion. Its oriented weights still require the
   local trial proof. This is internal to the assembly. -/
def Material :=
  ∀ (d₀ : ℕ) (r J : ℝ) (z : ℕ) (β : ℝ), 0 < β → ∀ C₀ : ℝ, 1 ≤ C₀ →
    ∃ (C c K : ℝ) (η : ℕ → ℝ) (t : PerRates) (A : ℕ), C₀ ≤ C ∧ 0 < c ∧
      0 ≤ K ∧ 4*recordK 10000*K ≤ C ∧ Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ h : ℕ in atTop, 0 ≤ η h ∧
        ∀ L : ℕ, A*h ≤ L → ∀ (n : ℕ) (g : Mesh L n h)
        (e : Sites (Torus L)) (H : Interaction e), Sheet d₀ r J z H →
        ∃ f : Frame e n, Perimeter t h f ∧ Exterior g (G β (energy H)) f C ∧
          Islands h islandCap (G β (energy H)) f (theta d₀ r J z β) C c ∧
          Records g f (div100 g) ∧ Flags g f (div100 g) ∧ Replace g f (div100 g) ∧
          Oriented g f (tiny K c h) (η h)

theorem supply (hg : Grid) (hm : Material) : Supply := by
  obtain ⟨A₀,h₀,hg⟩ := hg
  intro d₀ r J z β hβ C₀ hc₀
  obtain ⟨C,c,K,η,t,A,hc,hc',hk,hk',ht,hs⟩ := hm d₀ r J z β hβ C₀ hc₀
  refine ⟨C,c,t,max A A₀,hc,hc',?_⟩
  filter_upwards [eventually_ge_atTop h₀,hs,eventually_afford 10000 hk hc' ht] with h hh hs ha
  intro L hL e H hH
  obtain ⟨n,⟨g⟩⟩ := hg h hh L ((Nat.mul_le_mul_right _ (le_max_right ..)).trans hL)
  obtain ⟨f,hp,he,hi,hr,hf,hv,ho⟩ := hs.2 L
    ((Nat.mul_le_mul_right _ (le_max_left ..)).trans hL) n g e H hH
  obtain ⟨h0,h1,hw⟩ := assemble_records ha hs.1 ho hr hf hv
  exact ⟨n,g,div100 g,f,_,hp,he,hi,h0,h1,delta_price hk',hw⟩

theorem from_material (hg : Grid) (hm : Material) : TheoremB_statement :=
  from_supply (supply hg hm)

end TwoD.J
