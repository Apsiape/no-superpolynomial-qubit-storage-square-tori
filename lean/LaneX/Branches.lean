import LaneX.Recipe
import LaneJ.Scales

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

open Real
set_option maxHeartbeats 1400000

theorem wide_eventually (r : ℝ) :
    ∀ᶠ h : ℕ in atTop, ⌈r⌉₊ < junctionWidth h ∧ 10*junctionWidth h ≤ h := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hw : Tendsto junctionWidth atTop atTop := collar_top.comp ht
  filter_upwards [ht.eventually (radius_small 10),eventually_gt_atTop (0:ℕ),
    hw.eventually (eventually_gt_atTop ⌈r⌉₊)] with h h₁ h₂ h₃
  have hm : 0 < (h:ℝ) := by exact_mod_cast h₂
  have he : 10*(junctionWidth h:ℝ) ≤ h := by
    change 10*(collar h:ℝ) ≤ h
    exact h₁.trans ((log_le_sub_one_of_pos hm).trans (by linarith))
  exact ⟨h₃,by exact_mod_cast he⟩

def BranchWork : Prop :=
  ∀ (d₀ : ℕ) (r J : ℝ) (z : ℕ) (A B H₀ : ℝ), Budget (rateFun d₀ r J z) A B → 1 ≤ H₀ →
  ∃ (H : ℝ) (n₀ : ℕ), H₀ ≤ H ∧ ∀ᶠ h : ℕ in atTop, Large d₀ r J z h →
    let k := junctionWidth h
    ⌈r⌉₊ < k → 10*k ≤ h → ∀ L : ℕ, n₀*h ≤ L →
    ∀ (n : ℕ) (g : Mesh L n h) (e : Sites (Torus L)) (D : Interaction e),
      Sheet d₀ r J z D → ∀ f : TwoD.J.Frame e n, f.ringSet = margin g →
      ∀ i b, ∀ u : ℕ, 54*h ≤ u → u ≤ 66*h → Layout (chart g f i) h u k →
      ∀ R : Recipe g D (chart g f i) i b u k (rateFun d₀ r J z) A B,
      SingleBranch g f i b u k A H (boltz (1/2) (sectorsH g D i)) (trialOf R) (auxOf R)

theorem trials_of_branches (hb : BranchWork) : Trials := by
  intro d₀ r J z H₀ h₀
  obtain ⟨A,B,hc⟩ := fixed_budget (rateFun d₀ r J z)
  obtain ⟨H,n₀,hH,hw⟩ := hb d₀ r J z A B H₀ hc h₀
  refine ⟨A,B,H,n₀,hc.a,hc.b,hH,?_⟩
  filter_upwards [hw,large_eventually d₀ r J z,wide_eventually r] with h hwork hl hwide
  intro L hL n g e D hs f hf i b
  let a := chart g f i
  let k := junctionWidth h
  let E := rateFun d₀ r J z
  have ha (u : ℕ) (hu : u ≤ 66*h) : Nonempty (Recipe g D a i b u k E A B) :=
    make_recipe hs hl hf i b hu hwide.1 (by have := hwide.2; omega) hc
  let R (u : ℕ) (hu : u ≤ 66*h) := Classical.choice (ha u hu)
  let T : ℕ → Trial e := fun u => if hu : u ≤ 66*h then trialOf (R u hu) else ⟨1,1,1,1,1⟩
  refine ⟨T,?_⟩
  intro u hu₁ hu₂ ht
  have he : T u = trialOf (R u hu₂) := dite_eq_left hu₂
  rw [he]
  let R' := R u hu₂
  exact ⟨auxOf R', recipe_sectors R',recipe_sublists R' ht,recipe_eqs R' hc,
    fun _ => recipe_front R' hc ht,four_support R'.filters.full hc.four _,
    collar_support R'.filters.reduced hc.site _ _,
    hwork hl hwide.1 hwide.2 L hL n g e D hs f hf i b u hu₁ hu₂ ht R'⟩

theorem cuts_of_branches (hb : BranchWork) (hi : IslandRecovery_statement)
    (hc : CorrectionRecovery_statement) : UniformCuts :=
  cuts_of_trials (trials_of_branches hb) hi hc

example : BranchWork → TwoD.B.IslandRecovery_statement → TwoD.B.CorrectionRecovery_statement →
    TwoD.B.UniformCuts := cuts_of_branches

end TwoD.X
