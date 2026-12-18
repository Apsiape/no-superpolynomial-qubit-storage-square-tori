import LaneB.RimWindows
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
theorem isolated_link {A B Y X : Op ι} {W : Op (ι × κ)}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (hy : Y.PosDef) (hw : W.PosDef)
    (hc : Commute A B) (ht : Commute X B)
    (h₁ : Commute A Y ∧ Commute (liftR κ A) W) (h₂ : Commute X Y ∧ Commute (liftR κ X) W) :
    Commute (liftR κ X) (linkRec (boltz (1/2) (A+B)) Y W) ∧
    Commute (liftR κ X) (shortRec (boltz (1/2) (A+B)) Y W) := by
  let G := boltz (1/2) (A+B)
  have hg : IsUnit G := (boltz_pd (ha.add hb) _).isUnit
  have hY : Commute X (zPolar (dressed (A+B) Y)) := by
    rw [polar_split ha hb hy.isHermitian hy.isUnit hc h₁.1]
    exact polar_comm hb hy.isHermitian ht h₂.1
  have hW : Commute (liftR κ X) (zPolar (liftR κ G * W)) := by
    unfold G
    rw [lift_boltz,show liftR κ (A+B) = liftR κ A + liftR κ B from map_add (liftC κ) _ _]
    rw [← dressed,polar_split (lift_herm ha) (lift_herm hb) hw.isHermitian hw.isUnit
      (tack_comm hc) h₁.2]
    exact polar_comm (lift_herm hb) hw.isHermitian (tack_comm ht) h₂.2
  have hW' := comm_adjoint_unit (zPolar_unitary ((lift_unit hg).mul hw.isUnit)) hW
  have hY' := comm_adjoint_unit (zPolar_unitary (hg.mul hy.isUnit)) hY
  refine ⟨hW'.mul_right (tack_comm hY),?_⟩
  rw [short_last hg hy.isUnit hw.isUnit hy.isHermitian hw.isHermitian]
  exact (hW.mul_right (h₂.2.mul_right
    (tack_comm (commute_inverse hy.isUnit h₂.1)))).mul_right (tack_comm hY')

theorem split_coords [Nonempty κ] (hq : Factors p.right.insideᶜ q)
    (hh : Held F p.middle) (u : Finset (Torus L)) :
    ∃ A B : Op ι, lay q (A+B) = energy (parted F u) ∧ A.IsHermitian ∧ B.IsHermitian ∧
      Supported e uᶜ (lay q A) ∧ Supported e u (lay q B) := by
  obtain ⟨X,Y,h,ha,hb,hx,hy,h₁,h₂⟩ := split_zone (u := u) hh
  obtain ⟨A,hA⟩ := (hq X).mp (supported_mono Finset.inter_subset_left h₁)
  obtain ⟨B,hB⟩ := (hq Y).mp (supported_mono Finset.inter_subset_left h₂)
  exact ⟨A,B,by rw [lay_add,hA,hB,h],lay_herm q (hA.symm ▸ ha),lay_herm q (hB.symm ▸ hb),
    hA.symm ▸ hx,hB.symm ▸ hy⟩

theorem CoastEnds.isolated [Nonempty κ] (g : CoastEnds b p q P W)
    (hq : Factors p.right.insideᶜ q) (hh : Held F p.middle) {u : Finset (Torus L)}
    (hu : p.back ⊆ u) {D X : Op ι} (hd : lay q D = energy (parted F u))
    (hx : Supported e uᶜ (lay q X)) :
    Commute (liftR κ X) (linkRec (boltz (1/2) D) (traceRoot W) W) ∧
    Commute (liftR κ X) (shortRec (boltz (1/2) D) (traceRoot W) W) := by
  obtain ⟨A,B,he,ha,hb,hA,hB⟩ := split_coords hq hh u
  rw [lay_inj q (hd.trans he.symm)]
  exact isolated_link ha hb (trace_root_pd g.pd) g.pd
    ((lay_comm q).mp ((supported_prod _ _ _ _ hA hB).2 disjoint_compl_left))
    ((lay_comm q).mp ((supported_prod _ _ _ _ hx hB).2 disjoint_compl_left))
    (g.free (supported_mono (compl_le_compl hu) hA)) (g.free (supported_mono (compl_le_compl hu) hx))

end TwoD.B

