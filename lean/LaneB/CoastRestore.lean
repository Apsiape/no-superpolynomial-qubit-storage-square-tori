import LaneB.RimFlows
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
set_option linter.unusedSectionVars false
open TwoD.J
variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

variable {L h k n m d₀ z : ℕ} {e : Sites (Torus L)} {s : Finset (Torus L)}
  {r J β : ℝ} {F : Interaction e}
variable {b : CoastParams} {p : CoastLine s b.span ⌈b.range⌉₊ k}
theorem rotation_gram (U : Matrix.unitaryGroup ι ℂ) (A : Op ι) :
    zGram (rotate U ((U : Op ι)*A)) = zGram A := by
  rw [rotate,Unitary.conjStarAlgAut_star_apply,← mul_assoc,show star (U : Op ι)*(U : Op ι) = 1
    from U.property.1,one_mul,zGram,conjTranspose_mul,mul_assoc,← mul_assoc (U : Op ι),
    show (U : Op ι)*(U : Op ι)ᴴ = 1 from U.property.2,one_mul]
  rfl

theorem relative_gram {P A B : Op ι} (hb : IsUnit B) {δ : ℝ} (hd : δ < 1)
    (h : ‖rel B A - 1‖ ≤ δ) :
    Close (3*δ) (zGram (P*A)) (zGram (P*B)) := by
  have ht := close_amp P (relative_unit_close hb (Submonoid.one_mem _) h hd)
  simpa only [amp,zGram,conjTranspose_mul,mul_assoc] using ht

def Coast.base (p : Coast s m n h k) (F : Interaction e) :=
  energy (parted (parted F p.right.inside) p.left.inside)

structure CoastRestore (b : CoastParams) (F : Interaction e)
    (p : Coast s b.span ⌈b.range⌉₊ h k) where
  left : Alg e
  right : Alg e
  hl : Retained b k p.left.belt left
  hr : Retained b k p.right.belt right
  full : Matrix.unitaryGroup (Config e) ℂ
  approx : Matrix.unitaryGroup (Config e) ℂ
  error : ‖(full : Alg e) - (approx : Alg e)‖ ≤ b.err k
  supp : Supported e (ballOn s (5*h) ∩ (ballOn s h)ᶜ) (approx : Alg e)
  close : Close (3*b.err k) (zGram (rotate full (boltz (1/2) (energy F))))
    (zGram (boltz (1/2) (p.base F) * (left*right)))

set_option maxHeartbeats 650000 in
theorem coast_restore (hf : b.valid F) (p : Coast s b.span ⌈b.range⌉₊ h k)
    (hk : ⌈b.range⌉₊ ≤ k) (hl : b.load k ≤ 1) (he : b.err k < 1) :
    Nonempty (CoastRestore b F p) := by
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
  refine ⟨⟨L,R,hl',hr',U,⟨_,V⟩,hv',supported_mono p.gaps.rotation hv,?_⟩⟩
  have h₁ : K+(1:ℝ) • (X+Y) = energy F := by
    unfold K X Y Coast.base excision H
    rw [one_smul]
    abel
  have h₂ : boltz (1/2) (energy F) = (U : Alg e) *
      (boltz (1/2) K * rightFlow (genB K (X+Y)) 1) := by
    simpa only [h₁,mul_assoc] using cut_factor hK (hx.herm.add hy.herm) 1
  rw [h₂,rotation_gram]
  exact relative_gram (hl'.unit.mul hr'.unit) he hd'

end TwoD.B

