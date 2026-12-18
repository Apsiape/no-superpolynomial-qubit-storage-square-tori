import LaneB.CorrectionBudget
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

set_option maxHeartbeats 1700000 in
theorem build_windows (ha : Axial a o) (hf : BandForm a o h r k H m)
    (ht : jointTests a (8*H) m) (hs : scaleClean m)
    (hz : Z ⊆ a.active) (hn : Z.card ≤ (2*(70*h)+1)^2) (hH : 1 ≤ H)
    {c δ : ℝ} (p : RecoveryBudget H c δ h k) :
    Nonempty (BandWindows m a r k H δ) := by
  let F := m.interaction
  let B := onceCut a r k F
  let T := twiceCut a r k F
  let A := outerRate H
  let w := leftWeight a r k A
  have hA : 1 ≤ A := le_trans (by norm_num) (outerRate_large hH)
  have hw : ∀ x, 0 ≤ w x := fun x => (left_nn x).1
  have hd := fun x => (hf.localK.1 x).1
  have hB : Sheet ⌈H⌉₊ H H ⌈H⌉₊ B := prune_sheet hf.localK _
  have hk : 0 < k := by have := p.large; omega
  obtain ⟨hp,hW,hY⟩ := band_pd hf
  obtain ⟨h1,h2,h3,h4,h5⟩ := joint_windows hf ht hz
  have hu₁ : IsUnit (paddedRight m*paddedLeft m) :=
    (surround_unit hW.isUnit).mul (lift_unit hp.isUnit)
  have hu₂ : IsUnit (paddedTrace m*paddedLeft m) :=
    (lift_unit (external_unit hY.isUnit)).mul (lift_unit hp.isUnit)
  have hu₃ : IsUnit (external (Fin v.j) (bandY m)*bandP m) :=
    (external_unit hY.isUnit).mul hp.isUnit
  have hi := radial_pair (r := r) (lo := false) ha hf.localK hH p.large p.load
    (visible_sides e _ _) hu₁ h1 (fun _ h => (zone_joint hf h).1)
  have hj := radial_pair (r := r) (lo := false) ha hf.localK hH p.large p.load
    (visible_sides e _ _) hu₂ h2 (fun _ h => (zone_joint hf h).2.1)
  have hl := radial_pair (r := r) (lo := false) ha hf.localK hH p.large p.load
    (visible_external e _) hu₃ h3 (fun _ h => (zone_joint hf h).2.2)
  obtain ⟨hsep,hlg,hpol⟩ := first_free ha hf A
  obtain ⟨hu,⟨hspeed⟩⟩ := gauge_driver ha hA hd r k
  obtain ⟨da,db,dh⟩ := band_drivers hf hB hw hspeed hlg
  obtain ⟨ha',hm,hr⟩ := radial_nn hH k
  refine ⟨{
    other := B
    test := energy T
    ht := energy_hermitian _
    hk := hB
    w := w
    j := leftRadius a r k
    c := c
    a := radialShort H k
    q := 1
    p := gramRate A
    R := radialTime H k
    M := radialLong H
    u := recoverySpeed H
    C := 1
    g := recoveryCharge H c k
    n := k^3
    hL := front_outer hf F
    hw := hw
    hs := hsep
    hc := p.pos
    hc' := p.disk
    ha := ha'
    hR := hr
    hq := zero_le_one
    hm := hm
    hp := by unfold gramRate; linarith
    he := p.small
    hb := zone_polar ha hf hH p.large p.load h4 h5 p.pos p.time p.short p.long
    h₁ := hi.1.1
    h₂ := hj.2.1
    h₃ := zone_local hf hi.1.2
    h₄ := hl.1.1
    h₅ := hl.2.1
    hd := p.budget
    hu := hu
    hC := le_rfl
    da := da
    db := db
    dh := dh
    hV := hpol
    hn := cut_mod hf hs hH hu p.size hn p.speed
    hr := radial_restore ha hf h3 hH hk
    hg := add_le_add le_rfl (radial_collar_sum ha hA hd r k)
    hsmall := p.split
    hs' := p.error
    cost := p.total }⟩

theorem budget_correction {g : Mesh L n h} {f : TwoD.J.Frame e n} {i : Torus n}
    {b : Bool} (hH : 1 ≤ H) (hr : r ≤ 66*h)
    {c δ : ℝ} (p : RecoveryBudget H c δ h k) :
    TwoD.J.Correction g f i b r k H δ := by
  intro v m hf ht
  apply clean_reduction hf ht
  intro u M hf' ht' hs
  obtain ⟨w⟩ := build_windows (chart_axial g f i) hf' ht' hs (band_active i b r k)
    (band_size i b p.width hr) hH p
  exact correct_windows hf' w

end TwoD.B

