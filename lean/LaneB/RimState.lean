import LaneB.PhysicalEnds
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
variable {b : CoastParams} {p : Coast s b.span ⌈b.range⌉₊ h k}
  {q : Config e ≃ (ι × κ)} {P Y : Op ι} {W : Op (ι × κ)}
def rimState (A P : Op ι) (W : Op (ι × κ)) :=
  zGram (liftR κ (boltz (1/2) A)*(W*liftR κ P))

theorem CoastEnds.state [Nonempty κ] (g : CoastEnds b p q P W) {A : Op ι}
    {E T L R : Alg e} (he : Supported e p.left.insideᶜ E) (ht : Supported e p.right.inside T)
    (ha : Supported e p.middle (lay q A)) (hl : Supported e p.left.belt L)
    (hp : lay q P = boltz (1/2) E * L)
    (hw : inBasis q (zGram W) = zGram (boltz (1/2) T*R)) :
    inBasis q (rimState A P W) =
      zGram (boltz (1/2) (lay q A + E + T) * (L*R)) := by
  have h₁ : Commute (lay q A) E :=
    (supported_prod _ _ _ _ (supported_mono Finset.inter_subset_right ha) he).2 disjoint_compl_right
  have h₂ : Commute (lay q A + E) T :=
    Commute.add_left
      ((supported_prod _ _ _ _ (supported_mono Finset.inter_subset_left ha) ht).2 disjoint_compl_left)
      ((supported_prod _ _ _ _ (supported_mono (compl_le_compl p.contained) he) ht).2 disjoint_compl_left)
  have h₃ : Commute (boltz (1/2) T) L :=
    (supported_prod _ _ _ _ (supp_boltz ht _) hl).2
      (p.gaps.clear.symm.mono Finset.subset_union_right Finset.subset_union_left)
  rw [rimState,basis_gram,inBasis_mul,inBasis_mul,← lay,← lay,gram_rhs
    ((basis_gram q W).symm.trans hw)
    (show Commute (inBasis q W) (lay q P) from (basis_comm q).mpr g.clear.2.symm),lay_boltz,hp,boltz_pair h₂,boltz_pair h₁]
  simp only [mul_assoc]
  rw [← mul_assoc (boltz (1/2) T) L,h₃.eq,mul_assoc]

theorem ends_exist [Nonempty κ] (hf : b.valid F) (hq : Factors p.right.insideᶜ q)
    (u : CoastRestore b F p) :
    ∃ (A : Interaction e) (B P : Op ι) (W : Op (ι × κ)),
      b.valid A ∧ Held A p.middle ∧ lay q B = energy A ∧ CoastEnds b p q P W ∧
      Close (3*b.err k) (zGram (rotate u.full (boltz (1/2) (energy F))))
        (inBasis q (rimState B P W)) := by
  obtain ⟨A,E,T,ha,hh,he,ht,hs,hu,h₁⟩ := split_three p.contained hf
  obtain ⟨P,W,g,hp,hw⟩ := end_pair q hq (boltz_pd he (1/2)).isUnit (boltz_pd ht (1/2)).isUnit
    (supp_boltz hs _) (supp_boltz hu _) u.hl u.hr
  obtain ⟨B,hb⟩ := (hq _).mp (supported_mono Finset.inter_subset_left hh.energy_support)
  refine ⟨A,B,P,W,ha,hh,hb,g,?_⟩
  have hd : Supported e p.middle (lay q B) := by rw [hb]; exact hh.energy_support
  rw [g.state hs hu hd u.hl.supp hp hw,hb,← h₁]
  exact u.close

end TwoD.B

