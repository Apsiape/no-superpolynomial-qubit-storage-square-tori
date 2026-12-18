import LaneD.IslandChannel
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

theorem island_product (hh : 0 < h) (I : Finset (Finset (Torus L)))
    (hg : ∀ s ∈ I, ∀ t ∈ I, s ≠ t → ∀ x ∈ s, ∀ y ∈ t, 30*h ≤ torusDist x y)
    (hf : ∀ s ∈ I, IslandMap h s α ρ) :
    ∃ E : Channel (Config e) (Config e),
      (∀ s ∈ I, Uses (ballOn s h)ᶜ E) ∧ Fixes (I.card*α) ρ E := by
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨E,he,_⟩ := turn_channel (κ := τ) (one_mem (unitary (Alg e)))
    refine ⟨E,by simp,?_⟩
    intro X _
    simp [he,turnRef,TwoD.B.lift_one,amp,mass]
  | @insert s I hs ih =>
    have h1 := Finset.subset_insert s I
    obtain ⟨E,hE,he⟩ := ih (fun u hu v hv => hg u (h1 hu) v (h1 hv)) (fun u hu => hf u (h1 hu))
    obtain ⟨A,hA,hA',ha⟩ := hf s (Finset.mem_insert_self ..)
    obtain ⟨C,hc,hc'⟩ := channel_links A E
    refine ⟨C,?_,?_⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl|ht
      · exact uses_chain hc' hA'
      have hd := annulus_gap hh (hg s (Finset.mem_insert_self ..) t (h1 ht)
        (fun e => hs (e.symm ▸ ht)))
      intro X
      rw [hc']
      exact hA _ (fun _ hu => Finset.mem_compl.mpr (Finset.disjoint_left.mp hd hu)) _ (hE t ht X)
    · rw [Finset.card_insert_of_notMem hs,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
      exact fixes_chain hc ha he

def PatternMaps (h m : ℕ) (α : ℝ) (ρ : Op (Config e × τ)) :=
  ∀ s, TwoD.J.Pattern h m s → ∃ E : Channel (Config e) (Config e),
    (∀ x ∈ s, Uses (ballOn {x} h)ᶜ E) ∧ Fixes (TwoD.J.volume L * α) ρ E

theorem pattern_maps (hh : 0 < h) (ha : 0 ≤ α)
    (hf : ∀ t : Finset (Torus L), t.Nonempty → TwoD.J.Island h m t → IslandMap h t α ρ) :
    PatternMaps h m α ρ := by
  intro s hs
  obtain ⟨I,hi,hgap,rfl⟩ := hs
  let K := I.filter Finset.Nonempty
  have hk : K ⊆ I := Finset.filter_subset _ _
  have hne (s) (h : s ∈ K) := (Finset.mem_filter.mp h).2
  have hg := fun s h t h' => hgap s (hk h) t (hk h')
  have hn := spacing_card hh (I := K) hg hne
  obtain ⟨E,he,hE⟩ := island_product hh K hg (fun s hs => hf s (hne _ hs) (hi _ (hk hs)))
  refine ⟨E,?_,within_mono hE (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) ha)⟩
  intro x hx
  obtain ⟨u,hu,hx'⟩ := Finset.mem_biUnion.mp hx
  have hk' : u ∈ K := Finset.mem_filter.mpr ⟨hu,⟨x,hx'⟩⟩
  have hsub : ballOn {x} h ⊆ ballOn u h := by
    intro z hz
    obtain ⟨y,hy,hyz⟩ := (Finset.mem_filter.mp hz).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,by rwa [Finset.mem_singleton.mp hy],hyz⟩
  exact fun X => supported_mono (compl_le_compl hsub) (he _ hk' X)

end TwoD.D
