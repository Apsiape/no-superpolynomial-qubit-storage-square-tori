import LaneX.Exhibit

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


set_option maxHeartbeats 1600000

def Presentation : Prop :=
  ∀ (L n h : ℕ) (e : Sites (Torus L)) (g : Mesh L n h) (f : TwoD.J.Frame e n)
    (i : Torus n) (b : Bool) (u k : ℕ) (H : ℝ) (G : Alg e)
    (T : Trial e) (M : TwoD.J.Auxiliary e) (D : Alg e),
    Realization g f i b u k H G T M D (bandSites g f i b u k) →
    ∃ (v : TwoD.J.Visible) (m : BandModel e (bandSites g f i b u k) v),
      TwoD.J.Insertion g f i b G (posSquare (branch h u T D)) v ∧
      TwoD.J.Marginals h u T M D v ∧ BandForm (chart g f i) (corner g i) h u k H m ∧
      unitTests g (chart g f i) H m

theorem trials_of_presentation (hb : Presentation) : Trials := by
  intro d₀ r J z H₀ h₀
  obtain ⟨A,B,hc⟩ := fixed_budget (rateFun d₀ r J z)
  obtain ⟨H,hH,hw⟩ := threshold_exists d₀ r J z (rateFun d₀ r J z) H₀
  refine ⟨A,B,H,0,hc.a,hc.b,hH,?_⟩
  filter_upwards [large_eventually d₀ r J z,wide_eventually r] with h hl hwide
  intro L hL n g e D hs f hf i b
  let a := chart g f i
  let k := junctionWidth h
  let E := rateFun d₀ r J z
  have ha (u : ℕ) (hu : u ≤ 66*h) : ∃ R : Recipe g D a i b u k E A B,
      Funding a u k (reserve E J z h) R.M :=
    funded_recipe hs hl hf i b hu hwide.1 (by have := hwide.2; omega) hc
  let R (u : ℕ) (hu : u ≤ 66*h) := Classical.choose (ha u hu)
  let T : ℕ → Trial e := fun u => if hu : u ≤ 66*h then trialOf (R u hu) else ⟨1,1,1,1,1⟩
  refine ⟨T,?_⟩
  intro u hu₁ hu₂ ht
  have he : T u = trialOf (R u hu₂) := dite_eq_left hu₂
  rw [he]
  let R' := R u hu₂
  exact ⟨auxOf R', recipe_sectors R',recipe_sublists R' ht,recipe_eqs R' hc,
    fun _ => recipe_front R' hc ht,four_support R'.filters.full hc.four _,
    collar_support R'.filters.reduced hc.site _ _,
    fun P hP hi h₁ h₂ hp _ => hb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (exhibit hs (by have := hl.size; omega) (by have := hwide.1; have := hwide.2; omega)
        hw hu₁ hu₂ (by have := hwide.2; omega) ht R' (Classical.choose_spec (ha u hu₂))
        hP hi h₁ h₂ hp)⟩


theorem cuts_of_presentation (hb : Presentation) (hi : IslandRecovery_statement)
    (hc : CorrectionRecovery_statement) : UniformCuts :=
  cuts_of_trials (trials_of_presentation hb) hi hc

end TwoD.X
