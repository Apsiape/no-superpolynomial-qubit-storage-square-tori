import LaneD.Common
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

open Real
variable {L : ℕ} {e : Sites (Torus L)} {d₀ Z : ℕ} {r J β : ℝ} {g : Interaction e}
  {P : Finset (Torus L)} {a c : Fin g.count → Bool} {D : Finset (Fin g.count)}
  {x : Torus L} {n : ℕ} {s : ℝ} {b : Bounds} {F : Tests e} {conv : Convention}
  {ρ : Op (Config e × κ)} {C : ℝ}

theorem hs_split (X Y Z : Op ι) : hs (X-Z) ≤ hs (X-Y) + hs (Y-Z) := by
  conv_lhs => rw [← sub_add_sub_cancel X Y Z]
  exact hs_add _ _

theorem substitute_factors {U V F T X Y : Op ι} {ε δ W : ℝ} (h : hs (X-U*Y*F) ≤ ε)
    (hY : hs Y ≤ W) (hF : ‖F‖ ≤ W) (hV : V ∈ unitary _)
    (hu : ‖U-V‖ ≤ δ) (ht : ‖F-T‖ ≤ δ) :
    hs (X-V*Y*T) ≤ ε + (δ*W*W + W*δ) := by
  have hw := (hs_nn _).trans hY
  have hd := (norm_nonneg _).trans hu
  apply (hs_split _ (U*Y*F) _).trans
  apply add_le_add h
  rw [show U*Y*F-V*Y*T = (U-V)*Y*F + V*Y*(F-T) by noncomm_ring]
  apply (hs_add _ _).trans
  apply add_le_add
  · exact (hs_right _ _).trans (mul_le_mul
      ((hs_left _ _).trans (mul_le_mul hu hY (hs_nn _) hd)) hF (norm_nonneg _) (mul_nonneg hd hw))
  · apply (hs_right _ _).trans
    rw [hs_unitary_left (⟨V,hV⟩ : Matrix.unitaryGroup ι ℂ)]
    exact mul_le_mul hY ht (norm_nonneg _) hw

theorem absorb_outside {P : Finset S} {X : Op (Config d × κ)} {A : Alg d}
    (ha : Supported d Pᶜ A) (hx : Outside (d := d) P X) :
    Outside (d := d) P (liftR κ A * X) :=
  fun _ hb => (lift_disjoint disjoint_compl_right hb ha).mul_right (hx _ hb)

theorem factor_half {P : Finset S} {K A B : Alg d} (he : K = A+B)
    (ha : Supported d P A) (hb : Supported d Pᶜ B) :
    ∃ C, Supported d Pᶜ C ∧ G 1 K = boltz (1/2) A * C := by
  let t := (Real.sqrt (partition 1 K))⁻¹
  have hc := (supported_prod _ _ _ _ ha hb).2 disjoint_compl_right
  have hB : Supported d Pᶜ (boltz (1/2) B) :=
    support_iff_miss.mpr fun u hu i j =>
      ((support_iff_miss.mp hb u hu i j).smul_left (-(1/2:ℝ))).exp_left
  refine ⟨t • boltz (1/2) B,sup_smul _ hB,?_⟩
  have hg : boltz (1/2) K = boltz (1/2) A * boltz (1/2) B := by
    rw [he,boltz,smul_add,Matrix.exp_add_of_commute _ _ ((hc.smul_left _).smul_right _)]
    rfl
  rw [G,hg,mul_smul_comm]

theorem substitute_panel {R w q δ : ℝ}
    (hb : Bounded b β g) (hs : 0 ≤ s) (hs' : s ≤ s₀ b)
    (h : GoodPatches R w q s b β g ρ) (p : Panel e) (v : PanelParts p)
    (hc : CutSet g D a c) (hd : Divides (prune g a) p.patch)
    (hn : n ≤ L) (hp : p.patch ⊆ sq x n)
    (hm : (D.card:ℝ) ≤ R*w) (hk : (n:ℝ) ≤ R*w)
    (hG : ∃ C, Supported e p.patchᶜ C ∧ G 1 (cutBase β g a) = v.G * C)
    (hu : ‖pairU β g a c - v.U‖ ≤ δ) (hf : ‖pairF β g a c - p.R‖ ≤ δ) :
    let W := pairWall b s D.card
    ∃ Y, Intertwines (κ := κ) p Y ∧ TwoD.hs (powM ρ (1/2) - Y) ≤ exp (-q*w)+(δ*W*W+W*δ) := by
  intro W
  obtain ⟨Z,hZ,hB,he⟩ := h D a c p.patch x n hc hd hn hp hm hk
  have hr := pair_restore hb hc hs hs'
  have ha (A B : Alg e) : ‖liftR κ A - liftR κ B‖ ≤ ‖A - B‖ := by
    rw [← lift_sub];exact lift_norm _
  have h1 := substitute_factors he hB ((lift_norm _).trans hr.norm) (lift_unitary v.unit)
    ((ha _ _).trans hu) ((ha _ _).trans hf)
  refine ⟨_,?_,h1⟩
  obtain ⟨C,hC,hg⟩ := hG
  apply (panel_form p _).mpr
  refine ⟨_,absorb_outside hC hZ,?_⟩
  rw [hg,v.factor,lift_mul,lift_mul]
  simp only [mul_assoc]

end TwoD.D
