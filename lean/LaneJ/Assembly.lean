import LaneJ.Accounting

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {L n h d₀ z : ℕ} {g : Mesh L n h} {hn : 100 ∣ n} {d : Sites (Torus L)}
    {β C c D R δ N θ κ₀ : ℝ} {J r : ℝ} {f : Frame d n} {W X Y : Alg d} {t : PerRates}
set_option maxHeartbeats 1200000

def Assembled (d₀ : ℕ) (r J : ℝ) (z : ℕ) (β θ : ℝ) (C c : ℝ) (t : PerRates)
    (h L : ℕ) :=
  ∀ (e : Sites (Torus L)) (H : Interaction e), Sheet d₀ r J z H →
    ∃ (n : ℕ) (g : Mesh L n h) (hn : 100 ∣ n) (f : Frame e n) (δ : ℝ),
      Perimeter t h f ∧ Exterior g (G β (energy H)) f C ∧
      Islands h islandCap (G β (energy H)) f θ C c ∧
      0 ≤ δ ∧ δ ≤ 1 ∧ δ ≤ C*Real.exp (-c*(h:ℝ)) ∧ Displays g hn δ f.ω

def Supply :=
  ∀ (d₀ : ℕ) (r J : ℝ) (z : ℕ) (β : ℝ), 0 < β → ∀ C₀ : ℝ, 1 ≤ C₀ →
    ∃ (C c : ℝ) (t : PerRates) (A : ℕ), C₀ ≤ C ∧ 0 < c ∧
    ∀ᶠ h : ℕ in atTop, ∀ L : ℕ, A*h ≤ L →
      Assembled d₀ r J z β (theta d₀ r J z β) C c t h L

theorem ledger_ready {A : ℕ} (hβ : 0 < β) (hc : 1 ≤ C) (hc' : 0 < c)
    (hk : κ₀ ≤ C)
    (central_est : ∀ (S : Type) [Fintype S] [DecidableEq S] (e : Sites S) (H : Interaction e),
      Bounded (boxBounds 2 d₀ r J z β) β H → ∀ (F : Tests e) (X : Alg e), HC X →
      let W := G β (energy H)
      defect W X ≤ κ₀ * vol S * (grad F W X)^(theta d₀ r J z β))
    (prepared : ∀ᶠ h : ℕ in atTop, ∀ L : ℕ, A*h ≤ L →
      Assembled d₀ r J z β (theta d₀ r J z β) C c t h L)
    (hR : 1 ≤ R) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ L in atTop, LedgerBound d₀ r J z β (theta d₀ r J z β) C D R L := by
  have hH : t.A < t.H := by linarith [t.faster]
  obtain ⟨D,hD,hcD,hat,hbt,hvt⟩ := choose_D (R := R) hc' hH (t.apos.trans hH) t.vpos
  have hd : 0 < D := by linarith
  have hW := (width_top hd).comp vol_top
  refine ⟨D,hd,?_⟩
  filter_upwards [hW.eventually prepared, hW.eventually (eventually_gt_atTop 0),
    vol_top.eventually (grid_room hd A (by positivity)),
    vol_top.eventually (ready_late t hd hR hat.le hbt.le hvt.le)] with L hL hl hA hq
  rw [vol_sqrt] at hA
  have ha : A*width D (volume L) ≤ L := by exact_mod_cast hA
  intro e H hs F X Y hx hy
  obtain ⟨n,g,hn,f,δ,hp,he,hi,hδ,hu,hb,hv⟩ := hL L ha e H hs
  have hbnd := sheet_bounded hβ hs
  have hθ : 0 < theta d₀ r J z β := div_pos (alpha_pos _) (by norm_num)
  exact one_instance hc hc' hd hcD.le (by linarith) hl rfl hq hp he hi hδ hu hb hv hθ hk F hx hy
    (central_est _ _ _ hbnd _ _ hx) (central_est _ _ _ hbnd _ _ hy)

theorem from_supply (h : Supply) : TheoremB_statement := by
  apply commutators
  intro d₀ r J z β hβ
  obtain ⟨K,_,hK⟩ := centrality (boxBounds 2 d₀ r J z β) β hβ
  obtain ⟨C,c,t,A,hc,hc',hs⟩ := h d₀ r J z β hβ (max 1 K) (le_max_left ..)
  have ht : 1 ≤ C := (le_max_left ..).trans hc
  exact ⟨theta d₀ r J z β,C,div_pos (alpha_pos _) (by norm_num),ht,
    fun _ hR => ledger_ready hβ ht hc' ((le_max_right ..).trans hc) hK hs hR⟩

end TwoD.J
