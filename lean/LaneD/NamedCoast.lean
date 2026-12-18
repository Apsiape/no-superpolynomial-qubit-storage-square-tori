import LaneD.InsideCoast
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
set_option maxHeartbeats 650000 in
theorem named_restore (hf : b.valid F) (p : Coast s b.span ⌈b.range⌉₊ h k)
    (hk : ⌈b.range⌉₊ ≤ k) (hl : b.load k ≤ 1) (he : b.err k < 1) :
    ∃ u : CoastRestore b F p,
      (u.full : Alg e) = leftFlow (genA (p.base F) (energy F - p.base F)) 1 := by
  let H := parted F p.right.inside
  let K := p.base F
  let X := excision H p.left.inside
  let Y := excision F p.right.inside
  have hK : K.IsHermitian := energy_hermitian _
  have hh : b.valid H := prune_sheet hf _
  have hx : RimTerms (b := b) p.left X := excised_terms hh p.ne hk _
  have hy : RimTerms (b := b) p.right Y := excised_terms hf p.ne hk _
  have hs (t) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      ∃ F' : Interaction e, b.valid F' ∧ K+t • (X+Y) = energy F' :=
    ⟨_,restore_sheet hf p.right.inside p.left.inside ht,(restore_energy _ _ _ t).symm⟩
  have hd : Disjoint p.left.belt p.right.belt :=
    p.gaps.clear.mono Finset.subset_union_left Finset.subset_union_left
  obtain ⟨V,hv,hv'⟩ := rim_left hK hx hy hs hl
  obtain ⟨L,R,hl',hr',hd'⟩ := rim_right hK hx hy hd hs hl
  let U : Matrix.unitaryGroup (Config e) ℂ :=
    ⟨_,cut_unitary hK (hx.herm.add hy.herm) 1⟩
  refine ⟨⟨L,R,hl',hr',U,⟨_,V⟩,hv',supported_mono p.gaps.rotation hv,?_⟩,?_⟩
  case refine_2 =>
    have ht : energy F - p.base F = X+Y := by unfold X Y excision H Coast.base; abel
    rw [ht]
  have h₁ : K+(1:ℝ) • (X+Y) = energy F := by
    unfold K X Y Coast.base excision H
    rw [one_smul]
    abel
  have h₂ : boltz (1/2) (energy F) = (U : Alg e) *
      (boltz (1/2) K * rightFlow (genB K (X+Y)) 1) := by
    simpa only [h₁,mul_assoc] using cut_factor hK (hx.herm.add hy.herm) 1
  rw [h₂,rotation_gram]
  exact relative_gram (hl'.unit.mul hr'.unit) he hd'


end TwoD.D
