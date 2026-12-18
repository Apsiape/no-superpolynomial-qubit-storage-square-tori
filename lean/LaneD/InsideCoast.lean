import LaneD.CompleteRecovery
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

/-- Refine B.ring_place to the interior of the outer cut. -/
theorem ring_inside [Nonempty κ] (g : CoastEnds b p q P W) (hq : Factors p.right.insideᶜ q)
    {A B : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (ha' : Supported e p.middle (lay q A)) (hb' : Supported e p.middle (lay q B))
    (a : ℝ) (i : κ × κ) :
    Supported e p.left.inside (inFamily q (reduced a (ringRec A B (traceRoot W) W)) i) := by
  apply support_iff_miss.mpr
  intro x hx c d
  have hs := supported_mono (Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr hx))
    (unit_supported (d := e) x c d)
  have hbr : p.back ⊆ p.left.inside := by
    intro y hy
    by_contra hn
    exact Finset.disjoint_left.mp p.gaps.clear
      (Finset.mem_union_right _ (Finset.mem_compl.mpr hn)) hy
  have hr := supported_mono (compl_le_compl hbr) hs
  have hm := supported_mono (s := p.left.insideᶜ) (t := p.middleᶜ)
    (compl_le_compl Finset.inter_subset_right) hs
  obtain ⟨X,hX⟩ := (hq _).mp (supported_mono (compl_le_compl Finset.subset_union_right) hr)
  rw [← hX]
  apply Commute.symm
  apply (basis_comm q).mpr
  apply reduced_comm
  apply ring_comm g ha hb
  · exact (lay_comm q).mp (by rw [hX]; exact (supported_prod _ _ _ _ hm ha').2 disjoint_compl_left)
  · exact (lay_comm q).mp (by rw [hX]; exact (supported_prod _ _ _ _ hm hb').2 disjoint_compl_left)
  · rwa [hX]

set_option maxHeartbeats 950000 in
theorem recover_inside [Nonempty κ] (g : CoastEnds b p q P W) (hq : Factors p.right.insideᶜ q)
    {c : ℝ} (u : RimBudget b c k) (hf : b.valid F) (hh : Held F p.middle)
    {A : Op ι} (hA : lay q A = energy F) :
    ∃ C : Op (ι × κ), Close (b.gramFee c k) (trOut (Cᴴ*C)) 1 ∧
      Close (3*b.bandCost c k) (amp C (liftR κ (trOut (rimState A P W)))) (rimState A P W) ∧
      ∀ i, Supported e p.left.inside (inFamily q (reduced (b.gramFee c k) C) i) := by
  let H := parted F p.first.inside
  let D := parted H p.second.inside
  have h₁ : b.valid H := prune_sheet hf _
  have h₂ : Held H p.middle := hh.pruned _
  have h₃ : Held D p.middle := h₂.pruned _
  obtain ⟨B,hB⟩ := (hq _).mp (supported_mono Finset.inter_subset_left h₂.energy_support)
  obtain ⟨T,hT⟩ := (hq _).mp (supported_mono Finset.inter_subset_left h₃.energy_support)
  have ha : A.IsHermitian := lay_herm q (by rw [hA]; exact energy_hermitian _)
  have hb : B.IsHermitian := lay_herm q (by rw [hB]; exact energy_hermitian _)
  have ht : T.IsHermitian := lay_herm q (by rw [hT]; exact energy_hermitian _)
  have sa : Supported e p.middle (lay q A) := by rw [hA]; exact hh.energy_support
  have sb : Supported e p.middle (lay q B) := by rw [hB]; exact h₂.energy_support
  have st : Supported e p.middle (lay q T) := by rw [hT]; exact h₃.energy_support
  have hI := loc_echo hf p.ne u.range p.first u.echo hq
    (p.gaps.first_mid.trans Finset.inter_subset_left) hA hB
  have hJ := loc_echo h₁ p.ne u.range p.second u.echo hq
    (p.gaps.second_mid.trans Finset.inter_subset_left) hB hT
  obtain ⟨w₁,w₂⟩ := g.outer_windows hq ha hb sa sb hI
  obtain ⟨w₃,w₄⟩ := g.inner_windows hq hb ht sb st hJ
  obtain ⟨w₅,w₆⟩ := g.inner_windows hq ht hb st sb (hJ.reverse hb ht)
  have hy := trace_root_pd g.pd
  have hP := windows_polar hb ht hy.isHermitian g.pd.isHermitian hy.isUnit g.pd.isUnit
    u.pos.le u.time u.short u.long w₃ w₅ w₄ w₆
  have hL := (g.isolated hq hh (p.gaps.back_second.trans p.gaps.nested) hB
    (supported_mono p.gaps.front_first g.entrance)).1
  have htr : LocalTrunc A B T (traceRoot W) W (b.err k) (b.time k) := by
    intro t ht'
    obtain ⟨U,hu,hs,he⟩ := hI t ht'
    exact ⟨U,hu,he.trans (mul_le_mul_of_nonneg_right (b.local_pays k).1 (abs_nonneg _)),
      g.isolated hq h₂ p.gaps.back_second hT (supported_mono p.gaps.far_second hs)⟩
  obtain ⟨hg,hr⟩ := rim_recovery ha hb ht hy g.pd g.unit (trace_root_eq W) hL g.clear.2
    g.clear.1 u.pos u.disk (b.err_nn _) (b.time_nn _) b.long_nn hP w₁ w₂ htr u.band
  exact ⟨_,hg,hr,ring_inside g hq ha hb sa sb _⟩


end TwoD.D
