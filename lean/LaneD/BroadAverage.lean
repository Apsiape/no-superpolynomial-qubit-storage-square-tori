import LaneD.IslandProduct
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

theorem state_test_bound {ρ : Op ι} (h : IsState ρ) (T : Op ι) :
    |mass (ρ*T)| ≤ ‖T‖ := by
  let X := CFC.sqrt ρ
  have hx : X*Xᴴ = ρ := sqrt_gram ρ h.1.nonneg
  have hc := trace_cs X (T*X)
  rw [← mul_assoc,trace_mul_comm _ X,← mul_assoc,hx] at hc
  have hg := (mul_le_mul_of_nonneg_left (hs_left T X) (hs_nn X))
  rw [mul_left_comm,← pow_two,hs_sq,← mass_amp,hx,mass,h.2,Complex.one_re,mul_one] at hg
  exact (Complex.abs_re_le_norm _).trans (hc.trans hg)

theorem broad_norm (s : Finset S) (X : Op (Config d × κ)) :
    ‖amplify (averageOut s) X‖ ≤ ‖X‖ := by
  obtain ⟨E,he⟩ := eraser d s
  rw [← funext he,wide_pull]
  apply pull_norm
  rw [pull_one]
  simp only [wideK,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,one_mul,
    ← kron_sum_left,E.tp,one_kronecker_one,le_refl]

theorem broad_distance (s : Finset S) (X : Op (Config d × κ)) {δ : ℝ}
    (ht : ∀ x ∈ s, ‖X - amplify (twirl x) X‖ ≤ δ) :
    ‖X - amplify (averageOut s) X‖ ≤ (s.card:ℝ)*δ := by
  induction s using Finset.induction_on with
  | empty =>
    have he : amplify (averageOut ∅) X = X := block_ext fun i j => avg_empty (block X i j)
    simp [he]
  | @insert x s hx ih =>
    have he : amplify (averageOut s) X - amplify (averageOut (insert x s)) X =
        amplify (averageOut s) (X - amplify (twirl x) X) := by
      apply block_ext
      intro i j
      change averageOut s (block X i j) - averageOut (insert x s) (block X i j) =
        averageOut s (block X i j - twirl x (block X i j))
      rw [avg_sub,avg_insert hx,avg_twirl]
    rw [Finset.card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (amplify (averageOut s) X) _).trans
      (add_le_add (ih fun i hi => ht i (Finset.mem_insert_of_mem hi)) ?_)
    rw [he]
    exact (broad_norm _ _).trans (ht x (Finset.mem_insert_self ..))

end TwoD.D
