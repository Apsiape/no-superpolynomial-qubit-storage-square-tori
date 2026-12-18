import LaneD.FillTrace
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

variable {τ : Type} [Fintype τ] [DecidableEq τ]
variable {L h k n m d₀ z : ℕ} {e : Sites (Torus L)} {s : Finset (Torus L)}
  {r J β : ℝ} {F : Interaction e}
variable {b : CoastParams} {p : Coast s b.span ⌈b.range⌉₊ h k}
  {q : Config e ≃ (ι × κ)} {P Y : Op ι} {W : Op (ι × κ)}

variable {w R α y : ℝ} {B : Bounds} {ρ : Op (Config e × τ)}

variable {U : Matrix.unitaryGroup (Config e) ℂ} {δ ε : ℝ} {ω : Op (Config e × τ)}

open Real

def coastD (d₀ : ℕ) (r J : ℝ) (z : ℕ) (β : ℝ) : CoastParams :=
  ⟨d₀,r,|β| * J,z,TwoD.J.islandCap⟩

def IslandsReady (b : CoastParams) (γ : ℝ) (h : ℕ) :=
  ∃ k : ℕ, 0 < k ∧ 10*k ≤ h ∧ h ≤ 11*k ∧ ∃ c : ℝ, RimBudget b c k ∧
    b.price c k ≤ exp (-γ*h)

theorem islands_ready (b : CoastParams) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ h in atTop, IslandsReady b γ h := by
  obtain ⟨q,hq,hb⟩ := b.budgets
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.1 hb
  refine ⟨q/11,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (10*k₀+100)] with h hh
  let k := h/10
  have hu : h ≤ 11*k := by unfold k;omega
  obtain ⟨c,hc,he⟩ := hk₀ k (by unfold k;omega)
  refine ⟨k,by unfold k;omega,by unfold k;omega,hu,c,hc,he.trans (exp_le_exp.mpr ?_)⟩
  have h' : (h:ℝ) ≤ 11*k := by exact_mod_cast hu
  nlinarith

theorem uniform_pattern (hf : Sheet d₀ r J z F) (hb : Bounded B β F)
    (hl : coastFit TwoD.J.islandCap*h ≤ L)
    (hr : (coastWidth (coastD d₀ r J z β):ℝ) ≤ R) {γ : ℝ}
    (hi : IslandsReady (coastD d₀ r J z β) γ h)
    (hp : GoodPatches R h α (shortTime B) B β F ρ) (hv : ρ.PosDef) (ht : trace ρ = 1)
    (hα : 0 < α) :
    PatternMaps h TwoD.J.islandCap (8*exp (-α*h) + 5*exp (-γ*h)) ρ := by
  obtain ⟨k,hk,h₁,h₂,c,u,he⟩ := hi
  have hh : 0 < h := by omega
  have hd : exp (-α*h) < 1 := exp_lt_one_iff.mpr (by rw [neg_mul];exact neg_neg_of_pos (by positivity))
  apply pattern_maps hh (by positivity)
  intro t ht' ht''
  obtain ⟨p⟩ := coasts_exist ht'' ht' h₂ hk h₁ ⌈r⌉₊
  obtain ⟨E,hE,hE',hF⟩ := island_map (b := coastD d₀ r J z β) p hf (beta_sheet hf β)
    (by omega) hh ht'' hl hr hb (shortTime_pos B).le (min_le_right ..) hp hv ht hd u
  exact ⟨E,hE,hE',within_mono hF (by gcongr)⟩

end TwoD.D
