import LaneB.MovedTerm
import LaneB.Scan
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {L : ℕ} {e : Sites (Torus L)} {d₀ z : ℕ} {r J β : ℝ} {h : Interaction e}

theorem both_energy (β : ℝ) (h : Interaction d) :
    both (β • energy h) = ∑ i, both (β • h.term i) := by
  ext p q
  simp only [energy,Finset.smul_sum,both,Matrix.add_apply,kroneckerMap_apply,Matrix.sum_apply,
    Finset.sum_mul,Finset.mul_sum,Finset.sum_add_distrib]

theorem missed_edge (hh : Sheet d₀ r J z h) (t : Finset (Torus L)) (β : ℝ)
    (i : Fin h.count) (hi : i ∉ touching h (edgeSites t ⌈r⌉₊)) :
    siteSwap e t * both (β • h.term i) * siteSwap e t = both (β • h.term i) := by
  have hs : Supported e (h.supp i) (β • h.term i) :=
    support_iff_miss.mpr fun x hx a c =>
      (support_iff_miss.mp (h.localTerm i) x hx a c).smul_left β
  by_cases g : Disjoint t (h.supp i)
  · exact both_away hs g
  obtain ⟨x,hx,hxi⟩ := Finset.not_disjoint_iff.mp g
  apply both_inside hs
  intro y hy
  by_contra hn
  have hr : torusDist x y ≤ ⌈r⌉₊ := by
    exact_mod_cast (((hh.2 i).2 x hxi y hy).trans (Nat.le_ceil r))
  apply hi
  exact Finset.mem_biUnion.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,y,hn,hr⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxi⟩⟩

def perimeterRate (b : Bounds) (R : ℕ) : ℝ := 4*(R+1:ℝ)*b.I₀*termPrice b

theorem perimeterRate_nn (b : Bounds) (R : ℕ) : 0 ≤ perimeterRate b R := by
  have := termPrice_nn b
  unfold perimeterRate; positivity

theorem moved_cost {b : Bounds} (hh : Sheet d₀ r J z h) (hb : Bounded b β h)
    {x : Torus L} {s : ℕ} {t : Finset (Torus L)} (ht : Initial x s t) (hs : s ≤ L)
    {v : ℝ} (hv : |v| ≤ s₀ b) :
    let K := both (β • energy h)
    ‖kick K v (K - siteSwap e t * K * siteSwap e t)‖ ≤ perimeterRate b ⌈r⌉₊ * s := by
  let K := both (β • energy h)
  let R := ⌈r⌉₊
  let u := touching h (edgeSites t R)
  have hc : u.card ≤ 4*(R+1)*s*b.I₀ := (touching_card hb _).trans
    (Nat.mul_le_mul_right _ (edges_card ht hs _))
  let V (i : Fin h.count) := both (β • h.term i)
  let C i := V i - siteSwap e t * V i * siteSwap e t
  have he : K - siteSwap e t * K * siteSwap e t = ∑ i ∈ u,C i := by
    have g : K = ∑ i,V i := both_energy β h
    rw [g,Matrix.mul_sum,Matrix.sum_mul,← Finset.sum_sub_distrib]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    exact sub_eq_zero.mpr (missed_edge hh t β i hi).symm
  change ‖kick K v (K - siteSwap e t * K * siteSwap e t)‖ ≤ _
  rw [he,kick,Matrix.mul_sum,Matrix.sum_mul]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _ ∈ u,termPrice b)
  · exact Finset.sum_le_sum fun i _ => difference_kick hb hv t i
  rw [Finset.sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (termPrice_nn b)).trans
  push_cast
  unfold perimeterRate
  change _ ≤ 4*(R+1:ℝ)*b.I₀*termPrice b*s
  exact le_of_eq (by ring)

theorem right_moved (t : Finset S) (Z W : Twin d) :
    rightNorm (siteSwap d t * W * siteSwap d t) Z =
      rightNorm W (siteSwap d t * Z * siteSwap d t) := by
  let U : Matrix.unitaryGroup (Config d × Config d) ℂ := ⟨_,exchange_unitary d t⟩
  rw [rightNorm,rightNorm,← mul_assoc Z,hs_unitary_right U,mul_assoc (siteSwap d t) Z,
    mul_assoc (siteSwap d t),hs_unitary_left U,mul_assoc Z]

theorem moved_weight (b : Bounds) (t : Finset S) {K : Twin d} (hk : K.IsHermitian)
    {v : ℝ} (h : ∀ u, |u| ≤ s₀ b → ‖kick K u (K - siteSwap d t * K * siteSwap d t)‖ ≤ v)
    (Z : Twin d) :
    rightNorm (G 1 K) (siteSwap d t * Z * siteSwap d t) ≤ Real.exp (weightCost b * v) *
      ‖Z‖^(1-alpha b) * (rightNorm (G 1 K) Z)^(alpha b) := by
  let := config_ne d
  have h0 := h 0 (by rw [abs_zero]; exact (s₀_pos b).le)
  have hc : ‖K - siteSwap d t * K * siteSwap d t‖ ≤ v := by
    simpa only [kick,neg_zero,show boltz 0 K = 1 from by simp [boltz,NormedSpace.exp_zero],
      one_mul,mul_one] using h0
  rw [← right_moved,← exchange_G]
  refine change_weight b hk (exchanged_herm t hk) hc ?_ Z
  intro u hu
  exact (h u (by rw [abs_of_nonneg hu.1];exact hu.2)).trans
    (le_mul_of_one_le_left ((norm_nonneg _).trans hc) (by norm_num))

theorem sweep_weight {b : Bounds} (hh : Sheet d₀ r J z h) (hb : Bounded b β h)
    {x : Torus L} {s : ℕ} {t : Finset (Torus L)} (ht : Initial x s t) (hs : s ≤ L)
    (Z : Twin e) :
    let W := G β (energy h) ⊗ₖ G β (energy h)
    rightNorm W (siteSwap e t * Z * siteSwap e t) ≤
      Real.exp (weightCost b * (perimeterRate b ⌈r⌉₊ * s)) * ‖Z‖^(1-alpha b) *
        (rightNorm W Z)^(alpha b) := by
  have hk : (β • energy h).IsHermitian :=
    (energy_hermitian h).smul (show IsSelfAdjoint β by simp [IsSelfAdjoint])
  dsimp only
  rw [← G_scale β,← both_G hk]
  exact moved_weight b t (both_herm hk) (fun _ hv => moved_cost hh hb ht hs hv) Z

end TwoD.B
