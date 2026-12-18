import LaneB.Targets
import LaneB.Records
import LaneB.Replace
import LaneB.FinishFlags
import LaneB.BandInput
import LaneB.Perimeter
import LaneB.Exterior
import LaneB.Islands
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}

variable {d₀ z m : ℕ} {r J β C c A B H Q q : ℝ} {F : Interaction e} {t : PerRates}

theorem trunc_mass {D P X : Alg e} (hu : IsUnit D) (hp : hs (X*P) = 1) :
    0 < mass (zGram (X*D)) := by
  have ht := hs_right (X*D) (D⁻¹*P)
  rw [← mul_assoc, mul_assoc X D, Matrix.mul_nonsing_inv _ (D.isUnit_iff_isUnit_det.mp hu),
    mul_one,hp] at ht
  rw [zGram,mass_amp,← hs_sq]
  exact sq_pos_of_ne_zero (fun h => by rw [h,zero_mul] at ht; linarith)

def PatchWork (g : Mesh L n h) (f : TwoD.J.Frame e n) (k : ℕ) (A B H δ : ℝ) :=
  ∀ i, ∃ G₀ F, IsUnit F ∧ f.patch i = G₀*(F*Fᴴ)*G₀ᴴ ∧
    ∀ b : Bool, ∃ T : ℕ → Trial e, ∀ r : ℕ, 54*h ≤ r → r ≤ 66*h →
      Layout (chart g f i) h r k → ∃ m,
        SectorCuts G₀ (T r) m ∧ Sublists (chart g f i) h r k (T r) m ∧
        FilterEqs (chart g f i) h r k A B F (T r) m ∧
        (60*h < r → ∃ p, FrontData (chart g f i) h r k A B F (T r) m p) ∧
        FourSupport (chart g f i) r F A ∧ CollarSupport (chart g f i) r k (T r).Fr A ∧
        Correction g f i b r k H δ ∧ SingleBranch g f i b r k A H G₀ (T r) m

theorem localCuts {k : ℕ} {δ : ℝ} (hh : 1 ≤ H) (hp : PatchWork g f k A B H δ) :
    TwoD.J.LocalCuts g f k A B H δ := by
  intro i
  obtain ⟨G₀,F,hu,he,ht⟩ := hp i
  refine ⟨G₀,F,hu,he,fun b => ?_⟩
  obtain ⟨T,hT⟩ := ht b
  refine ⟨T,fun r hr hr' hl => ?_⟩
  obtain ⟨m,hs,hd,hf,hp,ha,hc,ho,hb⟩ := hT r hr hr' hl
  exact ⟨m,hs,hd,hf,hp,ha,hc,bands hh,ho,hb⟩

structure CutData (g : Mesh L n h) (F : Interaction e) (d₀ : ℕ) (r J : ℝ) (z : ℕ)
    (β : ℝ) (m : ℕ) (C c A B H Q q : ℝ) (t : PerRates) where
  U : Matrix.unitaryGroup (Config e) ℂ
  K : Alg e
  V : Alg e
  R : Torus n → Alg e
  ringSites : Torus n → Finset (Torus L)
  a : ℝ → Alg e
  b : ℝ → Alg e
  ha : Continuous a
  hb : Continuous b
  letters : seriesRatio t (volume L) h ≤ 1/2 → perCost t (volume L) h ≤ 1 →
      ∀ s ∈ Set.Icc (0:ℝ) 1, PerLetters t h (leftFlow a s) (b s - a s)
  sep : ∀ i j, i ≠ j → Disjoint (vertex g i ∪ ringSites i) (vertex g j ∪ ringSites j)
  outside : ∀ i, ringSites i ⊆ (interiors g)ᶜ
  patches : ∀ i, Supported e (vertex g i ∪ ringSites i) (R i)
  edge : Supported e (interiors g)ᶜ K
  factor : V * leftFlow a 1 = (Finset.univ.toList.map R).prod
  exactGram : zGram (rotate U (G β (energy F))) = zGram (K*V*leftFlow b 1)
  δ : ℝ
  hδ : 0 ≤ δ
  rot : rotatingTests U h δ
  cost : d₀^2*(2*δ) ≤ 2*islandScale C c (volume L) h
  windows : annuli h m (G β (energy F)) (sweepConst d₀ r J z β) C c
  work : PatchWork g (cutFrame U K V (leftFlow b 1) (leftFlow a 1) R ringSites)
    (junctionWidth h) A B H (correctionErr Q q (junctionWidth h))

theorem frameInputs (hβ : 0 < β) (hs : Sheet d₀ r J z F) (hh : 0 < h)
    (hc : 16 ≤ C) (hH : 1 ≤ H) (p : CutData g F d₀ r J z β m C c A B H Q q t) :
    ∃ f : TwoD.J.Frame e n, TwoD.J.FrameInputs g (G β (energy F)) f t m
      (theta d₀ r J z β) C c A B H Q q := by
  have hw := gibbs_hs F β
  have he : TwoD.hs (p.K*p.V*leftFlow p.b 1) = 1 := by
    have hm := congrArg mass p.exactGram
    rw [zGram,zGram,mass_amp,mass_amp,← hs_sq,← hs_sq,rotate_hs,hw] at hm
    nlinarith [show 0 ≤ TwoD.hs (p.K*p.V*leftFlow p.b 1) from Real.sqrt_nonneg _]
  have hu := left_unit p.ha 1
  have hx := exterior p.sep p.outside p.patches p.edge p.factor (trunc_mass hu he)
    hu p.exactGram hw hc
  have hn : 100 ∣ n := dvd_trans (by decide : 100 ∣ 200) g.even
  refine ⟨_,perimeter p.ha p.hb rfl rfl p.letters,hx,?_,records hx hn,flags hx hn,
    TwoD.B.replace hx hn,localCuts hH p.work⟩
  exact islands hβ hs hh (by linarith) p.hδ p.rot p.cost p.windows

def UniformCuts : Prop :=
  ∀ (d₀ : ℕ) (r J : ℝ) (z : ℕ) (β : ℝ), 0 < β → ∀ (m : ℕ) (C₀ : ℝ), 16 ≤ C₀ →
    ∃ (C c A B H Q q : ℝ) (t : PerRates) (n₀ : ℕ), C₀ ≤ C ∧ 0 < c ∧ 0 ≤ A ∧
      1 ≤ B ∧ 1 ≤ H ∧ 0 ≤ Q ∧ 0 < q ∧
      ∀ᶠ h : ℕ in atTop, ∀ L : ℕ, n₀*h ≤ L → ∀ (n : ℕ) (g : Mesh L n h)
        (e : Sites (Torus L)) (F : Interaction e), Sheet d₀ r J z F →
        Nonempty (CutData g F d₀ r J z β m C c A B H Q q t)

theorem inputs_of_cuts (hu : UniformCuts) : TwoD.J.Inputs := by
  refine ⟨grid,?_⟩
  intro d₀ r J z β hβ m C₀ _
  obtain ⟨C,c,A,B,H,Q,q,t,n₀,hC,hc,ha,hb,hh,hQ,hq,ht⟩ :=
    hu d₀ r J z β hβ m (max C₀ 16) (le_max_right _ _)
  refine ⟨C,c,A,B,H,Q,q,t,n₀,(le_max_left _ _).trans hC,hc,ha,hb,hh,hQ,hq,?_⟩
  filter_upwards [ht,eventually_gt_atTop (0:ℕ)] with h hp hpos
  intro L hl n g e F hs
  obtain ⟨p⟩ := hp L hl n g e F hs
  exact frameInputs hβ hs hpos ((le_max_right _ _).trans hC) hh p


end TwoD.B
