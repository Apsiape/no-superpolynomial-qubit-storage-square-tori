import LaneD.BarSpin
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.B TwoD.X
open TwoD.J (Mesh vertex volume)
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {F : Interaction e}
variable {d₀ z : ℕ} {r J β C q y : ℝ}

open Real

theorem bar_word (hf : Thin g F C) (hh : 0 < h) (hq : 0 ≤ q)
    (hl : volume L ≤ exp h) (hc : q+2 ≤ C) :
    ‖perU g F - X.word (barSpin g F)‖ ≤ exp (-q*h) := by
  let A := fun t => ∑ i, barGen g F i 0 t
  have ha : Continuous A := continuous_finsetSum _ (fun i _ => bar_cont g F i)
  have he (t : ℝ) : leftFlow A t = X.word (fun i => leftFlow (barGen g F i 0) t) :=
    word_flow (u := fun i => barGen g F i 0) (bar_cont g F) (bar_sup g F) (block_sep hh g) t
  have hu (t : ℝ) : leftFlow A t ∈ unitary (Alg e) := by
    rw [he]
    exact word_unitary fun i => left_unitary (bar_cont g F i) (bar_skew g F i) _
  unfold barSpin
  rw [← he]
  apply tiny_compare ha (genA_cont (ground_herm ..) (removed_herm ..)) hu hh hq
  intro t ht
  rw [genA,generator_A (segment_herm (ground_herm g F) (removed_herm g F) t)]
  change ‖cutIntegral 0 (meshH g F t) (∑ i, rimTerm g F i) - ∑ i, barGen g F i 0 t‖ ≤ _
  rw [cut_sum (mesh_herm ..) _ (by norm_num : |(0:ℝ)| ≤ 1/2),← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hf i t ht 0 (Or.inl rfl)).2)).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right ((nodes_le g hh).trans hl) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) h)]

def junctionU (g : Mesh L n h) (F : Interaction e) (b : X.Base g e) (i : Torus n) :=
  barSpin g F i * angularU g F b i

theorem basis_close (hf : Thin g F C) (hh : 0 < h) (hq : 0 ≤ q)
    (hl : volume L ≤ exp h) (hc : q+2 ≤ C) (b : X.Base g e) :
    ‖(X.basis g F b : Alg e) - X.word (junctionU g F b)‖ ≤ exp (-q*h) := by
  have he : X.word (barSpin g F) * X.word (angularU g F b) = X.word (junctionU g F b) :=
    word_zip (fun i j hij => (supported_prod _ _ _ _ (bar_local g F i)
      (supported_mono (Finset.subset_union_left (s₂ := margin g j)) (angular_local g F b j).1)).2
      (block_sep hh g i j hij))
  have hu := word_unitary (D := angularU g F b)
    (fun i => spin_unitary (b.herm i) (angular_herm g F b i))
  rw [← he]
  change ‖perU g F * _ - _‖ ≤ _
  rw [← sub_mul]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (unitary_bound hu)).trans
    (bar_word hf hh hq hl hc))

end TwoD.D
