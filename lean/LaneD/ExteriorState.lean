import LaneD.Substitute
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

def MatchesPanel {p : Panel e} (v : PanelParts p) (g : Interaction e) (β R w δ : ℝ)
    (nMax : ℕ) :=
  ∃ (D : Finset (Fin g.count)) (a c : Fin g.count → Bool) (x : Torus L) (n : ℕ),
    CutSet g D a c ∧ Divides (prune g a) p.patch ∧ n ≤ L ∧ p.patch ⊆ sq x n ∧
    (D.card:ℝ) ≤ R*w ∧ (n:ℝ) ≤ R*w ∧ D.card ≤ nMax ∧
    (∃ C, Supported e p.patchᶜ C ∧ G 1 (cutBase β g a) = v.G * C) ∧
    ‖pairU β g a c - v.U‖ ≤ δ ∧ ‖pairF β g a c - p.R‖ ≤ δ

theorem wall_mono (hs : 0 ≤ s) {u v : ℝ} (_hu : 0 ≤ u) (huv : u ≤ v) :
    wall s u ≤ wall s v := by
  have := kernelPair_nn
  unfold wall
  gcongr

theorem pairWall_mono (b : Bounds) (hs : 0 ≤ s) {m n : ℕ} (hm : m ≤ n) :
    pairWall b s m ≤ pairWall b s n := by
  have hw := wall_mono hs (cutMass_nn b m) (v := cutMass b n) (by
    have := zero_le_one.trans b.hJ
    unfold cutMass
    gcongr)
  exact mul_le_mul hw hw (wall_pos _ _).le (wall_pos _ _).le

def panelLoss (q w δ W : ℝ) := exp (-q*w)+(δ*W*W+W*δ)

theorem match_error {R w q δ : ℝ} {nMax : ℕ}
    (hb : Bounded b β g) (hs : 0 ≤ s) (hs' : s ≤ s₀ b) (hδ : 0 ≤ δ)
    (h : GoodPatches R w q s b β g ρ) {p : Panel e} {v : PanelParts p}
    (hm : MatchesPanel v g β R w δ nMax) :
    ∃ Y, Intertwines (κ := κ) p Y ∧
      TwoD.hs (powM ρ (1/2) - Y) ≤ panelLoss q w δ (pairWall b s nMax) := by
  obtain ⟨D,a,c,x,n,hc,hd,hn,hp,h1,h2,h3,hG,hu,hf⟩ := hm
  obtain ⟨Y,hy,he⟩ := substitute_panel hb hs hs' h p v hc hd hn hp h1 h2 hG hu hf
  refine ⟨Y,hy,he.trans ?_⟩
  have hw := pairWall_mono b hs h3
  have := pairWall_pos b s D.card
  have := pairWall_pos b s nMax
  unfold panelLoss
  gcongr

/-- The common exterior congruence. No inverse or norm bound on Z. -/
theorem free_exterior {I : Type} [Fintype I] {f : I → Panel e} (v : ∀ i, PanelParts (f i))
    {R w q δ : ℝ} {nMax : ℕ} (hb : Bounded b β g) (hs : 0 ≤ s) (hs' : s ≤ s₀ b)
    (hδ : 0 ≤ δ) (hρ : ρ.PosDef) (ht : trace ρ = 1)
    (h : GoodPatches R w q s b β g ρ)
    (hm : ∀ i, MatchesPanel (v i) g β R w δ nMax)
    (hd : ∀ i j, i ≠ j → Disjoint (f i).region (f j).region)
    {l : List I} (hl : l.Nodup) (hl' : ∀ i, i ∈ l)
    (he : Fintype.card I * panelLoss q w δ (pairWall b s nMax) < 1) :
    let U := liftR κ (rotations v l)
    ∃ Z : Op (Config e × κ), (∀ i, Outside (d := e) (f i).patch Z) ∧
      IsState (Z * liftR κ (weights v l) * Zᴴ) ∧
      Within (4 * (Fintype.card I * panelLoss q w δ (pairWall b s nMax)))
        (conjugateC Uᴴ ρ) (Z * liftR κ (weights v l) * Zᴴ) := by
  let ε := panelLoss q w δ (pairWall b s nMax)
  have he' : (∑ _ : I, ε) < 1 := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul];exact he
  have h1 := common_weight v hd hl hl' (powM_mid_hs hρ ht (by simp : ((1/2:ℂ)).re = 1/2))
    (δ := fun _ => ε) he' (fun i => match_error hb hs hs' hδ h (hm i))
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,(powM_half_pd ρ).isHermitian.eq,
    powM_sq hρ] using h1

end TwoD.D
