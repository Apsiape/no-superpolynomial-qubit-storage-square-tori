import LaneB.IsolatedPolar
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
set_option linter.unusedSectionVars false
open TwoD.J
variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L h r k n : ℕ} {e : Sites (Torus L)} {a : Axes (Torus L)} {o : Torus L}
  {H : ℝ}

variable {Z : Finset (Torus L)} {v : TwoD.J.Visible} {m : BandModel e Z v}

def frees (s : Finset S) (Y : Alg d) (W : Op (Config d × κ)) :=
  ∀ X : Alg d, Supported d s X → Commute X Y ∧ Commute (liftR κ X) W

theorem polar_far {s : Finset S} {Y : Alg d} {K : Alg d} {W : Op (Config d × κ)}
    (hy : Y.PosDef) (hw : W.PosDef) (h : frees s Y W)
    (hK : ∃ A B, K = A+B ∧ A.IsHermitian ∧ B.IsHermitian ∧
      Supported d s A ∧ Supported d sᶜ B)
    {X : Alg d} (hx : Supported d s X) :
    Commute X (zLog (dressed K Y) + K) ∧ Commute X (zPolar (dressed K Y)) ∧
    Commute (liftR κ X) (zPolar (liftR κ (boltz (1/2) K) * W)) := by
  obtain ⟨A,B,rfl,ha,hb,hs,ht⟩ := hK
  have hc := (supported_prod _ _ _ _ hs ht).2 disjoint_compl_right
  have hd := (supported_prod _ _ _ _ hx ht).2 disjoint_compl_right
  have h₁ := (h A hs).1
  have h₂ := (h A hs).2
  rw [log_split ha hb hy.isHermitian hy.isUnit hc h₁, polar_split ha hb hy.isHermitian hy.isUnit hc h₁,
    show -A + zLog (dressed B Y) + (A+B) = zLog (dressed B Y) + B by abel]
  refine ⟨(log_comm hb hy.isHermitian hd (h X hx).1).add_right hd,
    polar_comm hb hy.isHermitian hd (h X hx).1,?_⟩
  rw [lift_boltz,show liftR κ (A+B) = liftR κ A + liftR κ B from map_add (liftC κ) _ _]
  rw [← dressed,polar_split (lift_herm ha) (lift_herm hb) hw.isHermitian hw.isUnit (tack_comm hc) h₂]
  exact polar_comm (lift_herm hb) hw.isHermitian (tack_comm hd) (h X hx).2

theorem comm_adjoint_unit {X A : Op ι} (hu : A ∈ unitary (Op ι)) (hc : Commute X A) :
    Commute X Aᴴ := by
  rw [← unitary_inv hu]
  exact commute_inverse (IsUnit.of_mul_eq_one _ hu.2) hc

theorem parted_far (F : Interaction d) {s : Finset S} {Y : Alg d} {W : Op (Config d × κ)}
    (hy : Y.PosDef) (hw : W.PosDef) (h : frees s Y W)
    {X : Alg d} (hx : Supported d s X) :
    let K := energy (parted F s)
    let G := boltz (1/2) K
    Commute X (zLog (dressed K Y) + K) ∧ Commute X (zPolar (dressed K Y)) ∧
    Commute (liftR κ X) (linkRec G Y W) ∧ Commute (liftR κ X) (shortRec G Y W) := by
  intro K G
  have hg : IsUnit G := (boltz_pd (energy_hermitian _) _).isUnit
  obtain ⟨hL,hY,hW⟩ := polar_far hy hw h (apart_energy F s) hx
  have hW' := comm_adjoint_unit (zPolar_unitary ((lift_unit hg).mul hw.isUnit)) hW
  have hY' := comm_adjoint_unit (zPolar_unitary (hg.mul hy.isUnit)) hY
  refine ⟨hL,hY,hW'.mul_right (tack_comm hY),?_⟩
  rw [short_last hg hy.isUnit hw.isUnit hy.isHermitian hw.isHermitian]
  exact (hW.mul_right ((h X hx).2.mul_right
    (tack_comm (commute_inverse hy.isUnit (h X hx).1)))).mul_right (tack_comm hY')

theorem front_link {P : Op (τ × ι)} {T : Op (ι × κ)}
    (hc : ∀ i j, Commute (liftR κ (subBlock P i j)) T) :
    Commute (liftR κ P) (surround τ T) := by
  let X := (liftR κ P).submatrix (Equiv.prodAssoc τ ι κ).symm (Equiv.prodAssoc τ ι κ).symm
  have he : Commute (external τ T) X := (front_comm _ _).mpr fun i j => (hc i j).symm
  have hu : unassoc X = liftR κ P := rfl
  have hf := congrArg unassoc he.symm.eq
  rw [unassoc_mul,unassoc_mul,hu] at hf
  exact hf

theorem front_support {P : Op (τ × Config d)} {s : Finset S}
    (hc : ∀ X, Supported d sᶜ X → Commute (external τ X) P) (i j : τ) :
    Supported d s (subBlock P i j) := by
  refine support_iff_miss.mpr fun x hx u v => ?_
  exact ((front_comm _ _).mp (hc _ (supported_mono
    (Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr hx)) (unit_supported x u v))) i j).symm

theorem exit_region (hf : BandForm a o h r k H m) (lo : Bool) :
    frees (cutPart a r k lo) (bandY m) (bandW m) := by
  intro X hx
  have he : cutPart a r k lo ⊆ (sideCollar a r k true)ᶜ := by
    intro x hx'
    rw [cutPart_iff] at hx'
    apply Finset.mem_compl.mpr
    intro h
    apply (collar_low h).1
    cases lo
    · exact edge_inclusion hx'
    · exact hx'
  exact ⟨bandY_free hf (supported_mono he hx),bandW_free hf (supported_mono he hx)⟩

theorem front_outer (hf : BandForm a o h r k H m) (F : Interaction e) :
    Commute (liftR (Fin v.y) (bandP m))
      (outerLink (Fin v.j) (boltz (1/2) (energy (parted F (cutPart a r k false)))) (bandY m) (bandW m)) := by
  apply front_link
  intro i j
  have hs : sideCollar a r k false ⊆ cutPart a r k false := by
    intro x hx
    exact (cutPart_iff _).mpr (collar_high hx).1
  obtain ⟨_,hw,hy⟩ := band_pd hf
  exact (parted_far F hy hw (exit_region hf false) (supported_mono hs
    (front_support (fun _ hh => bandP_free hf hh) i j))).2.2.1

end TwoD.B

