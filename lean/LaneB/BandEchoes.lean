import LaneB.PolarRegion
import LaneB.RadialRestore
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

def onceCut (a : Axes (Torus L)) (r k : ℕ) (F : Interaction e) :=
  parted F (cutPart a r k false)

def twiceCut (a : Axes (Torus L)) (r k : ℕ) (F : Interaction e) :=
  parted (onceCut a r k F) (cutPart a r k true)

theorem zone_free (hf : BandForm a o h r k H m) (lo : Bool) {X : Alg e}
    (hx : Supported e (cutZone a r k lo) X) :
    Commute (external (Fin v.j) X) (bandP m) ∧
    Commute (liftR (Fin v.y) X) (bandW m) ∧ Commute X (bandY m) := by
  have hs : Supported e (sideCollar a r k false)ᶜ X :=
    supported_mono (fun _ h => Finset.mem_compl.mpr (Finset.mem_filter.mp h).2.2.1) hx
  have ht : Supported e (sideCollar a r k true)ᶜ X :=
    supported_mono (fun _ h => Finset.mem_compl.mpr (Finset.mem_filter.mp h).2.2.2) hx
  exact ⟨bandP_free hf hs,bandW_free hf ht,bandY_free hf ht⟩

theorem zone_joint (hf : BandForm a o h r k H m) {X : Alg e}
    (hx : Supported e (cutZone a r k false) X) :
    Commute (bothSides (Fin v.j) (Fin v.y) X) (paddedRight m*paddedLeft m) ∧
    Commute (bothSides (Fin v.j) (Fin v.y) X) (paddedTrace m*paddedLeft m) ∧
    Commute (external (Fin v.j) X) (external (Fin v.j) (bandY m)*bandP m) := by
  obtain ⟨hp,hw,hy⟩ := zone_free hf false hx
  have hc := wrap_comm (τ := Fin v.j) hw
  rw [surround_lift] at hc
  have ht := extend_comm (τ := Fin v.j) hy
  exact ⟨hc.mul_right (tack_comm hp),(tack_comm ht).mul_right (tack_comm hp),ht.mul_right hp⟩

theorem zone_local (hf : BandForm a o h r k H m)
    (hz : ∀ t : ℝ, |t| ≤ radialTime H k → ∃ U ∈ unitary (Alg e),
      Supported e (cutZone a r k false) U ∧
      ‖echo (energy m.interaction) (energy (onceCut a r k m.interaction)) t-U‖ ≤ radialShort H k*|t|) :
    LocalTrunc (energy m.interaction) (energy (onceCut a r k m.interaction))
      (energy (twiceCut a r k m.interaction)) (bandY m) (bandW m) (radialShort H k) (radialTime H k) := by
  intro t ht
  obtain ⟨U,hu,hs,hh⟩ := hz t ht
  obtain ⟨_,hw,hy⟩ := band_pd hf
  have h : cutZone a r k false ⊆ cutPart a r k true :=
    fun _ h => (cutPart_iff _).mpr ((Finset.mem_filter.mp h).2.1 rfl)
  exact ⟨U,hu,hh,(parted_far (onceCut a r k m.interaction) hy hw (exit_region hf true)
    (supported_mono h hs)).2.2⟩

theorem zone_polar (ha : Axial a o) (hf : BandForm a o h r k H m)
    (hH : 1 ≤ H) (hk : 10000*(⌈H⌉₊+1) ≤ k) (hw : 8*radialLoad H ≤ k)
    (h₁ : WindowTests (e := e) (liftC (Fin v.y)) (bandW m) (8*H))
    (h₂ : WindowTests (e := e) (ContinuousLinearMap.id ℂ (Alg e)) (bandY m) (8*H))
    {c : ℝ} (hc : 0 < c) (hr : 1 ≤ radialTime H k)
    (hs : radialShort H k ≤ c) (hm : 2*radialLong H ≤ c * Real.exp (radialTime H k)) :
    PolarTests (energy (onceCut a r k m.interaction)) (energy (twiceCut a r k m.interaction))
      (bandY m) (bandW m) c := by
  obtain ⟨_,hW,hY⟩ := band_pd hf
  have hp : Sheet ⌈H⌉₊ H H ⌈H⌉₊ (onceCut a r k m.interaction) := prune_sheet hf.localK _
  obtain ⟨hu,hv⟩ := radial_pair (r := r) (lo := true) ha hp hH hk hw
    (visible_lift e _) hW.isUnit h₁ (fun _ h => (zone_free hf true h).2.1)
  obtain ⟨hx,hy⟩ := radial_pair (r := r) (lo := true) ha hp hH hk hw
    (visible_id e) hY.isUnit h₂ (fun _ h => (zone_free hf true h).2.2)
  exact windows_polar (energy_hermitian _) (energy_hermitian _) hY.isHermitian hW.isHermitian
    hY.isUnit hW.isUnit hc.le hr hs hm hx.1 hy.1 hu.1 hv.1

theorem first_free (ha : Axial a o) (hf : BandForm a o h r k H m) (A : ℝ) :
    let K := energy (onceCut a r k m.interaction)
    let w := leftWeight a r k A
    SeparatedColumn w (leftRadius a r k) e (shortRec (boltz (1/2) K) (bandY m) (bandW m)) ∧
    FreeAt w (zLog (dressed K (bandY m)) + K) ∧ FreeAt w (zPolar (dressed K (bandY m))) := by
  obtain ⟨_,hw,hy⟩ := band_pd hf
  have hh := fun X (hx : Supported e (cutPart a r k false) X) =>
    parted_far m.interaction hy hw (exit_region hf false) hx
  have hu (x) (hx : leftWeight a r k A x ≠ 0) (i j : Local e x) :
      Supported e (cutPart a r k false) (unitAt e x i j) :=
    supported_mono (Finset.singleton_subset_iff.mpr ((cutPart_iff (a := a) (r := r) (k := k) (lo := false) x).mpr (left_mem hx))) (unit_supported _ _ _)
  exact ⟨fun _ hx _ h => (hh _ (supported_mono (left_ball ha hx) h)).2.2.2,
    fun x hx i j => (hh _ (hu x hx i j)).1.symm,fun x hx i j => (hh _ (hu x hx i j)).2.1.symm⟩

end TwoD.B

