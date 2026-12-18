import LaneX.Sectors
import LaneX.Letters
import LaneX.Recovery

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

/- Remaining local construction on the fixed amplitude. Every S and T in
   this interface is for the same density, frame, chart and patch. -/
def AtPatch (g : Mesh L n h) (f : TwoD.J.Frame e n) (i : Torus n) (b : Bool)
    (A B H : ℝ) (G₀ Y : Alg e) :=
  let k := junctionWidth h
  let a := chart g f i
  ∃ T : ℕ → Trial e, ∀ u : ℕ, 54*h ≤ u → u ≤ 66*h → Layout a h u k → ∃ v,
    SectorCuts G₀ (T u) v ∧ Sublists a h u k (T u) v ∧ FilterEqs a h u k A B Y (T u) v ∧
    (60*h < u → ∃ w, FrontData a h u k A B Y (T u) v w) ∧ FourSupport a u Y A ∧
    CollarSupport a u k (T u).Fr A ∧ SingleBranch g f i b u k A H G₀ (T u) v

def Trials : Prop :=
  ∀ (d₀ : ℕ) (r J : ℝ) (z : ℕ) (H₀ : ℝ), 1 ≤ H₀ →
  ∃ (A B H : ℝ) (n₀ : ℕ), 0 ≤ A ∧ 1 ≤ B ∧ H₀ ≤ H ∧
    ∀ᶠ h : ℕ in atTop, ∀ L : ℕ, n₀*h ≤ L →
    ∀ (n : ℕ) (g : Mesh L n h) (e : Sites (Torus L)) (D : Interaction e),
      Sheet d₀ r J z D → ∀ f : TwoD.J.Frame e n, f.ringSet = margin g →
      ∀ i b, AtPatch g f i b A B H (boltz (1/2) (sectorsH g D i))
        (entire g D (sectors g e D) i)

theorem construct_of_trials (ht : Trials) : Construction := by
  intro d₀ r J z β hβ C₀ c₀ H₀ _ hc₀ hH₀
  obtain ⟨A,B,H,n₀,ha,hb,hh,hw⟩ := ht d₀ r (β*J) z H₀ hH₀
  let cost := 4*(d₀:ℝ)^2*testCost d₀ r (β*J) z
  refine ⟨max C₀ cost,min c₀ 1,A,B,H,schedule d₀ r (β*J) z,n₀,le_max_left _ _,
    lt_min hc₀ zero_lt_one,min_le_left _ _,ha,hb,hh,?_⟩
  filter_upwards [hw,large_eventually d₀ r (β*J) z] with h hwork hl
  intro L hL n g e F hs
  have hp : 0 < h := by have := hl.size; omega
  have hr : ⌈r⌉₊ ≤ h := by have := hl.radius; omega
  let D := scaled F β
  let s := sectors g e D
  let f := frame (raw g s F β)
  refine ⟨raw g s F β,exact_frame g s hs hβ hp hr,frame_letters hs hβ hl g s,
    frame_rotation hs hβ hp hr (sector_angular g D) (le_max_right _ _) (min_le_right _ _),?_⟩
  intro i
  exact ⟨boltz (1/2) (s.K i),entire g D s i,entire_unit g D s i,patch_factor g s F β i,
    hwork L hL n g e D (scale_sheet hs hβ) f rfl i⟩

theorem cuts_of_trials (ht : Trials) (hi : IslandRecovery_statement)
    (hc : CorrectionRecovery_statement) : UniformCuts :=
  assemble (construct_of_trials ht) (island_part hi) (correction_part hc)

example : Trials → TwoD.B.IslandRecovery_statement → TwoD.B.CorrectionRecovery_statement →
    TwoD.B.UniformCuts := cuts_of_trials

end TwoD.X
