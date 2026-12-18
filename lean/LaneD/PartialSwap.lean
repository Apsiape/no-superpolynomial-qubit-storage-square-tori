import LaneD.Restoration
import LaneB.SweepPrice
import LaneB.CoastSplit
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

theorem both_swap {h : Interaction d} {P : Finset S} (hd : Divides h P) (β : ℝ)
    (t : Finset S) (i : Fin h.count) :
    siteSwap d t * both (β • h.term i) * siteSwap d t = both (β • h.term i) →
    siteSwap d (t ∩ P) * both (β • h.term i) * siteSwap d (t ∩ P) = both (β • h.term i) := by
  intro hv
  have hs : Supported d (h.supp i) (β • h.term i) := supported_scale (h.localTerm i) _
  by_cases hz : h.term i = 0
  · simp [hz,both]
  rcases hd i hz with hin|hout
  · rw [both_scoped hs (t ∩ P),Finset.inter_assoc,Finset.inter_eq_right.mpr hin,← both_scoped hs t]
    exact hv
  · exact both_away hs (Finset.disjoint_left.mpr fun x hx hy =>
      Finset.mem_compl.mp (hout hy) (Finset.mem_inter.mp hx).2)

theorem swap_fixed {h : Interaction d} {P : Finset S} (hd : Divides h P) (β : ℝ) :
    siteSwap d P * both (β • energy h) * siteSwap d P = both (β • energy h) := by
  rw [both_energy,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have hs : Supported d (h.supp i) (β • h.term i) := supported_scale (h.localTerm i) _
  by_cases hz : h.term i = 0
  · simp [hz,both]
  rcases hd i hz with hin|hout
  · exact both_inside hs hin
  · exact both_away hs (Finset.disjoint_left.mpr fun x hx hy => Finset.mem_compl.mp (hout hy) hx)

theorem swap_comm {h : Interaction d} {P : Finset S} (hd : Divides h P) (β t : ℝ) :
    Commute (siteSwap d P) (boltz t (both (β • energy h))) := by
  have h' := exchange_boltz P (both (β • energy h)) t
  rw [swap_fixed hd] at h'
  change _ * _ = _ * _
  conv_rhs => lhs;rw [h']
  rw [mul_assoc,exchange_sq,mul_one]

variable {L : ℕ} {e : Sites (Torus L)} {d₀ z : ℕ} {r J β : ℝ} {h : Interaction e}

theorem partial_miss {P : Finset (Torus L)} (hd : Divides h P) (hh : Sheet d₀ r J z h)
    (t : Finset (Torus L)) (β : ℝ) (i : Fin h.count)
    (hi : i ∉ touching h (edgeSites t ⌈r⌉₊)) :
    siteSwap e (t ∩ P) * both (β • h.term i) * siteSwap e (t ∩ P) = both (β • h.term i) :=
  both_swap hd β t i (missed_edge hh t β i hi)

theorem partial_cost {b : Bounds} {P : Finset (Torus L)} (hd : Divides h P)
    (hh : Sheet d₀ r J z h) (hb : Bounded b β h)
    {x : Torus L} {s : ℕ} {t : Finset (Torus L)} (ht : Initial x s t) (hs : s ≤ L)
    {v : ℝ} (hv : |v| ≤ s₀ b) :
    let K := both (β • energy h)
    ‖kick K v (K - siteSwap e (t ∩ P) * K * siteSwap e (t ∩ P))‖ ≤ perimeterRate b ⌈r⌉₊ * s := by
  let K := both (β • energy h)
  let R := ⌈r⌉₊
  let u := touching h (edgeSites t R)
  have hc : u.card ≤ 4*(R+1)*s*b.I₀ := (touching_card hb _).trans
    (Nat.mul_le_mul_right _ (edges_card ht hs _))
  let V (i : Fin h.count) := both (β • h.term i)
  let C i := V i - siteSwap e (t ∩ P) * V i * siteSwap e (t ∩ P)
  have he : K - siteSwap e (t ∩ P) * K * siteSwap e (t ∩ P) = ∑ i ∈ u,C i := by
    have g : K = ∑ i,V i := both_energy β h
    rw [g,Matrix.mul_sum,Matrix.sum_mul,← Finset.sum_sub_distrib]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    exact sub_eq_zero.mpr (partial_miss hd hh t β i hi).symm
  change ‖kick K v (K - siteSwap e (t ∩ P) * K * siteSwap e (t ∩ P))‖ ≤ _
  rw [he,kick,Matrix.mul_sum,Matrix.sum_mul]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _ ∈ u,termPrice b)
  · exact Finset.sum_le_sum fun i _ => difference_kick hb hv (t ∩ P) i
  rw [Finset.sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (termPrice_nn b)).trans
  push_cast
  unfold perimeterRate
  change _ ≤ 4*(R+1:ℝ)*b.I₀*termPrice b*s
  exact le_of_eq (by ring)


theorem sweep_kick {b : Bounds} {P : Finset (Torus L)} (hd : Divides h P)
    (hh : Sheet d₀ r J z h) (hb : Bounded b β h)
    {x : Torus L} {n : ℕ} {t : Finset (Torus L)} (ht : Initial x n t) (hn : n ≤ L)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ s₀ b) :
    ‖kick (both (β • energy h)) s (siteSwap e (t ∩ P))‖ ≤
      Real.exp (perimeterRate b ⌈r⌉₊ * n * s) := by
  let _ := config_ne e
  let K := both (β • energy h)
  let X := siteSwap e (t ∩ P)
  have he : kick K s X = ratioFlow K (X*K*X) s * X := by
    unfold X
    rw [kick,ratioFlow,exchange_boltz,mul_assoc,mul_assoc,mul_assoc,exchange_sq,mul_one]
  rw [he]
  apply (norm_mul_le _ _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) (unitary_bound (exchange_unitary _ _))).trans
  exact ratioFlow_bound hs fun u hu => partial_cost hd hh hb ht hn
    (by rw [abs_of_nonneg hu.1];exact hu.2.trans hs')

end TwoD.D
