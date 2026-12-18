import LaneB.ExitFree
import LaneB.RadialSum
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

theorem front_test (hf : BandForm a o h r k H m)
    (ht : WindowTests (e := e) (external (Fin v.j)) (external (Fin v.j) (bandY m)*bandP m) (8*H))
    (x : Torus L) (j : ℕ) :
    Admissible (d := e) (external (Fin v.j)) (bandP m)
      (ballOn {x} j ∩ sideCollar a r k false) (Real.exp (lens H)*Real.exp (lens H*j)) := by
  intro U hu hs
  have he : sideCollar a r k false ⊆ (sideCollar a r k true)ᶜ := by
    intro y hy
    apply Finset.mem_compl.mpr
    intro hh
    exact (collar_low hh).1 (edge_inclusion (collar_high hy).1)
  have hc := extend_comm (τ := Fin v.j) (bandY_free hf
    (supported_mono (Finset.Subset.trans Finset.inter_subset_right he) hs))
  rw [← drop_commuting (external_unit (band_pd hf).2.2.isUnit) hc]
  exact ht x j U hu (supported_mono Finset.inter_subset_left hs)

theorem radial_restore (ha : Axial a o) (hf : BandForm a o h r k H m)
    (ht : WindowTests (e := e) (external (Fin v.j)) (external (Fin v.j) (bandY m)*bandP m) (8*H))
    (hH : 1 ≤ H) (hk : 0 < k) :
    OuterRestore (leftWeight a r k (outerRate H)) (sideCollar a r k false) (bandP m) 1 := by
  intro x hx X hX
  let t := 1200*(k+a.d x)
  let s := sideCollar a r k false
  let B := fun y : Torus L => ballOn {y} (2*t) ∩ s
  obtain ⟨u,v₁,p,q,h⟩ := axial_four ha r t
  have hs : Supported e (B u ∪ B v₁ ∪ B p ∪ B q ∪ sᶜ) X := by
    apply support_iff_miss.mpr
    intro y hy
    simp only [B,Finset.mem_union,Finset.mem_inter,Finset.mem_compl,not_or,not_not] at hy
    apply hX y hy.2
    by_contra! he
    have hd := front_limit (outerRate_large hH) hx hy.2 he
    have ht := (collar_high hy.2).2.2.2
    have hm := h y (by unfold t; omega) (by unfold t; omega)
    simp only [fourAt,Finset.mem_union] at hm
    tauto
  have hb := region_four (visible_external e (Fin v.j)) (band_pd hf).1.isUnit
    (by positivity : 0 < Real.exp (lens H)*Real.exp (lens H*↑(2*t))) (front_test hf ht u _)
    (front_test hf ht v₁ _) (front_test hf ht p _) (front_test hf ht q _)
    (fun _ hs' => bandP_free hf hs') hs
  rw [one_mul,auxRelative_apply]
  exact hb.trans (mul_le_mul_of_nonneg_right (front_price hH hk hx) (norm_nonneg _))

end TwoD.B

