import LaneX.Charged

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
set_option maxHeartbeats 860000
variable {u k : ℕ} {a : Axes S} {W : ChartTable d} {E : ℝ → ℝ}
variable {f : TwoD.J.Frame e n}

def Funding (a : Axes S) (u k : ℕ) (C : ℝ) (X : Alg d) :=
  ∃ M N, X = M*N ∧ Supported d (inner a u k) M ∧ Supported d (outer a u k) N ∧
    Controlled C M ∧ IsUnit N

theorem funding (hw : Listed a h u k E W) (hi : Indexed h W) (hh : 0 < h)
    {Y : Alg d} (hy : Supported d (outer a u k) Y) (hu : IsUnit Y) (J : ℝ) (z : ℕ) :
    Funding a u k (reserve E J z h) (endFlow (selectTerms W (keepClean a h u k))*Y) := by
  let p := fun s (z : Address) => rootBall a h u k z.2 z.1 s ⊆ inner a u k
  let q := fun s (z : Address) => ¬p s z ∧ rootBall a h u k z.2 z.1 s ⊆ outer a u k
  have he : ∀ s z, keepClean a h u k s z ↔ p s z ∨ q s z := by
    intro s z
    unfold keepClean p q
    tauto
  have h₁ : ∀ i ∈ W.radii, ∀ z ∈ W.sites, p i z → rootBall a h u k z.2 z.1 i ⊆ inner a u k :=
    fun _ _ _ _ hp => hp
  have h₂ : ∀ i ∈ W.radii, ∀ z ∈ W.sites, q i z → rootBall a h u k z.2 z.1 i ⊆ outer a u k :=
    fun _ _ _ _ hq => hq.2
  rw [select_pair hw (separated_halves a u k) he (fun _ _ hp hq => hq.1 hp) h₁ h₂,mul_assoc]
  exact ⟨_,_,rfl,selected_local hw h₁,support_pair (selected_local hw h₂) hy,
    select_control hw hi hh p J z,((end_growth (select_listed hw q)).1.unit.mul hu)⟩

theorem funded_recipe (hs : Sheet d₀ r J z F) (hl : Large d₀ r J z h)
    (hf : f.ringSet = margin g) (i : Torus n) (b : Bool) (hu : u ≤ 66*h)
    (hk : ⌈r⌉₊ < k) (hk' : k ≤ h) (hc : Budget (rateFun d₀ r J z) A B) :
    ∃ R : Recipe g F (chart g f i) i b u k (rateFun d₀ r J z) A B,
    Funding (chart g f i) u k (reserve (rateFun d₀ r J z) J z h) R.M := by
  obtain ⟨V,hv⟩ := angular_organized hs hl hf i u k
  have hh : 0 < h := by have := hl.size; omega
  have hp : Supported e (outer (chart g f i) u k) (perPatch g F i) :=
    left_supported (per_cont g F i)
      (fun _ => supported_mono (shell_outer hf hu hk' hh i) (project_support _ _)) _
  have hg := per_growth hs hl hf i u k
  have hM := combine_base hv hg hp hc.a hc.clean hc.rates
  obtain ⟨⟨W,hw,hs'⟩,⟨W₁,h₁,h₁'⟩⟩ := zone_tables hs hk
    (show sector g i (!b) ⊆ vertex g i from Finset.inter_subset_left) f u (shorter h u)
  obtain ⟨W₂,h₂,h₂'⟩ := (zone_tables hs hk
    (show sector g i b ⊆ vertex g i from Finset.inter_subset_left) f u false).2
  exact ⟨⟨_,_,W,hatFlow k (shorter h u) W₁,hatFlow k false W₂,hM,hw,hs',
    ⟨W₁,h₁,h₁',rfl⟩,⟨W₂,h₂,h₂',rfl⟩⟩,funding hv.list (base_indexed hv) hh hp hg.unit J z⟩


theorem funded_split {X Y : Alg d} (hf : Funding a u k C X)
    (ht : Trail d a k (54*h) Y u) (hy : IsUnit Y) (hu : u ≤ 66*h)
    (h₁ : ‖Y‖ ≤ exp ((u:ℝ)-54*h)) (h₂ : ‖Y⁻¹‖ ≤ exp ((u:ℝ)-54*h)) :
    ∃ M N, X*Y = M*N ∧ Supported d (inner a u k) M ∧ Supported d (outer a u k) N ∧
      Controlled (C+12*h) M ∧ IsUnit N := by
  obtain ⟨M,N,hx,hi,ho,hb,hn⟩ := hf
  have hp : Supported d (inner a u k) Y := trail_gap ht
  have hc := (supported_prod _ _ _ _ hp ho).2 (separated_halves a u k)
  have hu' : (u:ℝ) ≤ 66*h := by exact_mod_cast hu
  have hY : Controlled (12*h) Y := raise_control ⟨hy,h₁,h₂⟩ (by linarith)
  exact ⟨M*Y,N,by rw [hx,mul_assoc,← hc.eq,mul_assoc],support_pair hi hp,ho,
    controlled_mul hb hY,hn⟩

end TwoD.X
