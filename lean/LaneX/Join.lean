import LaneB.Realize

noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.X
open TwoD.B TwoD.J

set_option linter.unusedSectionVars false

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {F : Interaction e}
variable {d₀ z m : ℕ} {r J β C c A B H Q q : ℝ} {t : PerRates}

/- Common frame for the two orientations and all three estimates. -/
structure Raw (e : Sites (Torus L)) (n : ℕ) where
  U : Matrix.unitaryGroup (Config e) ℂ
  K : Alg e
  V : Alg e
  R : Torus n → Alg e
  ringSites : Torus n → Finset (Torus L)
  a : ℝ → Alg e
  b : ℝ → Alg e

def frame (p : Raw e n) : TwoD.J.Frame e n :=
  cutFrame p.U p.K p.V (leftFlow p.b 1) (leftFlow p.a 1) p.R p.ringSites

structure Exact (g : Mesh L n h) (F : Interaction e) (β : ℝ) (p : Raw e n) : Prop where
  ha : Continuous p.a
  hb : Continuous p.b
  sep : ∀ i j, i ≠ j → Disjoint (patchSites g (frame p) i) (patchSites g (frame p) j)
  outside : ∀ i, p.ringSites i ⊆ (interiors g)ᶜ
  patches : ∀ i, Supported e (patchSites g (frame p) i) (p.R i)
  edge : Supported e (interiors g)ᶜ p.K
  factor : p.V * leftFlow p.a 1 = (Finset.univ.toList.map p.R).prod
  gram : zGram (rotate p.U (G β (energy F))) = zGram (p.K*p.V*leftFlow p.b 1)

def LettersAt (p : Raw e n) (t : PerRates) (h : ℕ) :=
  seriesRatio t (volume L) h ≤ 1/2 → perCost t (volume L) h ≤ 1 →
  ∀ s ∈ Set.Icc (0:ℝ) 1, PerLetters t h (leftFlow p.a s) (p.b s - p.a s)

def RotationAt (p : Raw e n) (d₀ h : ℕ) (C c : ℝ) :=
  ∃ δ : ℝ, 0 ≤ δ ∧ rotatingTests p.U h δ ∧ d₀^2*(2*δ) ≤ 2*islandScale C c (volume L) h

def TrialWork (g : Mesh L n h) (f : TwoD.J.Frame e n) (k : ℕ) (A B H : ℝ) :=
  ∀ i, ∃ G₀ F, IsUnit F ∧ f.patch i = G₀*(F*Fᴴ)*G₀ᴴ ∧
    ∀ b : Bool, ∃ T : ℕ → Trial e, ∀ u : ℕ, 54*h ≤ u → u ≤ 66*h →
      Layout (chart g f i) h u k → ∃ v,
        SectorCuts G₀ (T u) v ∧ Sublists (chart g f i) h u k (T u) v ∧
        FilterEqs (chart g f i) h u k A B F (T u) v ∧
        (60*h < u → ∃ w, FrontData (chart g f i) h u k A B F (T u) v w) ∧
        FourSupport (chart g f i) u F A ∧ CollarSupport (chart g f i) u k (T u).Fr A ∧
        SingleBranch g f i b u k A H G₀ (T u) v

def RepairAt (g : Mesh L n h) (f : TwoD.J.Frame e n) (H Q q : ℝ) :=
  ∀ i b u, 54*h ≤ u → u ≤ 66*h → Layout (chart g f i) h u (junctionWidth h) →
    Correction g f i b u (junctionWidth h) H (correctionErr Q q (junctionWidth h))

theorem finish_trials {f : TwoD.J.Frame e n}
    (ht : TrialWork g f (junctionWidth h) A B H) (hc : RepairAt g f H Q q) :
    PatchWork g f (junctionWidth h) A B H (correctionErr Q q (junctionWidth h)) := by
  intro i
  obtain ⟨G₀,Y,hu,he,hy⟩ := ht i
  refine ⟨G₀,Y,hu,he,fun b => ?_⟩
  obtain ⟨T,hT⟩ := hy b
  refine ⟨T,fun u h₁ h₂ hl => ?_⟩
  obtain ⟨v,hs,hd,hf,hp,ha,hb,hv⟩ := hT u h₁ h₂ hl
  exact ⟨v,hs,hd,hf,hp,ha,hb,hc i b u h₁ h₂ hl,hv⟩

theorem finish_frame {p : Raw e n} (he : Exact g F β p) (hl : LettersAt p t h)
    (hr : RotationAt p d₀ h C c) (hw : TrialWork g (frame p) (junctionWidth h) A B H)
    (hi : annuli h m (G β (energy F)) (sweepConst d₀ r J z β) C c)
    (hc : RepairAt g (frame p) H Q q) :
    Nonempty (CutData g F d₀ r J z β m C c A B H Q q t) := by
  obtain ⟨δ,hδ,hrot,hcost⟩ := hr
  exact ⟨⟨p.U,p.K,p.V,p.R,p.ringSites,p.a,p.b,he.ha,he.hb,hl,he.sep,he.outside,
    he.patches,he.edge,he.factor,he.gram,δ,hδ,hrot,hcost,hi,finish_trials hw hc⟩⟩

/- Uniform thresholds may be chosen after rates, before volumes. -/
def IslandsPart : Prop :=
  ∀ (d₀ : ℕ) (r J : ℝ) (z : ℕ) (β : ℝ), 0 < β → ∀ m : ℕ,
  ∃ C₁ c₁ : ℝ, 0 < c₁ ∧ ∀ C c : ℝ, C₁ ≤ C → 0 < c → c ≤ c₁ →
  ∃ n₁ : ℕ, ∀ᶠ h : ℕ in atTop, 0 < h → ∀ L : ℕ, n₁*h ≤ L →
  ∀ (e : Sites (Torus L)) (F : Interaction e), Sheet d₀ r J z F →
    annuli h m (G β (energy F)) (sweepConst d₀ r J z β) C c

def CorrectionPart : Prop :=
  ∀ (d₀ : ℕ) (r J : ℝ) (z : ℕ) (β : ℝ), 0 < β →
  ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∃ Q q : ℝ, 0 ≤ Q ∧ 0 < q ∧
  ∃ n₁ : ℕ, ∀ᶠ h : ℕ in atTop, 0 < h → ∀ L : ℕ, n₁*h ≤ L →
  ∀ (n : ℕ) (g : Mesh L n h) (e : Sites (Torus L)) (F : Interaction e), Sheet d₀ r J z F →
  ∀ f : TwoD.J.Frame e n, (∀ i, f.ringSet i ⊆ (interiors g)ᶜ) →
    (∀ i j, i ≠ j → Disjoint (patchSites g f i) (patchSites g f j)) → RepairAt g f H Q q

def Construction : Prop :=
  ∀ (d₀ : ℕ) (r J : ℝ) (z : ℕ) (β : ℝ), 0 < β →
  ∀ C₀ c₀ H₀ : ℝ, 16 ≤ C₀ → 0 < c₀ → 1 ≤ H₀ →
  ∃ (C c A B H : ℝ) (t : PerRates) (n₀ : ℕ),
    C₀ ≤ C ∧ 0 < c ∧ c ≤ c₀ ∧ 0 ≤ A ∧ 1 ≤ B ∧ H₀ ≤ H ∧
    ∀ᶠ h : ℕ in atTop, ∀ L : ℕ, n₀*h ≤ L → ∀ (n : ℕ) (g : Mesh L n h)
      (e : Sites (Torus L)) (F : Interaction e), Sheet d₀ r J z F →
      ∃ p : Raw e n, Exact g F β p ∧ LettersAt p t h ∧ RotationAt p d₀ h C c ∧
        TrialWork g (frame p) (junctionWidth h) A B H

theorem assemble (build : Construction) (islands : IslandsPart) (correction : CorrectionPart) :
    UniformCuts := by
  intro d₀ r J z β hβ m C₀ h₀
  obtain ⟨C₁,c₁,hc₁,hi⟩ := islands d₀ r J z β hβ m
  obtain ⟨H₀,hH₀,hc⟩ := correction d₀ r J z β hβ
  obtain ⟨C,c,A,B,H,t,n₀,hC,hc',hle,hA,hB,hH,hp⟩ :=
    build d₀ r J z β hβ (max C₀ C₁) c₁ H₀ (h₀.trans (le_max_left _ _)) hc₁ hH₀
  obtain ⟨n₁,h₁⟩ := hi C c ((le_max_right _ _).trans hC) hc' hle
  obtain ⟨Q,q,hQ,hq,n₂,h₂⟩ := hc H hH
  refine ⟨C,c,A,B,H,Q,q,t,n₀+n₁+n₂,(le_max_left _ _).trans hC,hc',hA,hB,
    hH₀.trans hH,hQ,hq,?_⟩
  filter_upwards [hp,h₁,h₂,eventually_gt_atTop (0:ℕ)] with h hbuild his hco hh
  intro L hL n g e F hs
  rw [Nat.add_mul,Nat.add_mul] at hL
  obtain ⟨p,he,hl,hr,hw⟩ := hbuild L (by omega) n g e F hs
  exact finish_frame he hl hr hw (his hh L (by omega) e F hs)
    (hco hh L (by omega) n g e F hs (frame p) he.outside he.sep)

end TwoD.X
