import LaneB.TensorRecord
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {τ : Type} [Fintype τ]

theorem half_le {A B X Y D : Op ι} (h : A ≤ X+D) (k : B ≤ Y+D) :
    (1/2:ℝ) • (A+B) ≤ (1/2:ℝ) • (X+Y) + D := by
  apply (smul_le_smul_of_nonneg_left (add_le_add h k) (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq
  module

theorem coin_error {r : ℝ} {T : Op ι} (n : ℕ) (f g : List Bool → Op ι)
    (h : ∀ bs, bs.length = n → RelErr r T (f bs) (g bs)) :
    RelErr r T (coinMean n f) (coinMean n g) := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    have hh (b : Bool) := ih (fun l => f (b::l)) (fun l => g (b::l)) fun l hl =>
      h (b::l) (by simp [hl])
    rw [coinMean,coinMean]
    exact ⟨half_le (hh false).1 (hh true).1,half_le (hh false).2 (hh true).2⟩

def mixOp (p : τ → ℝ) (A : τ → Op ι) := ∑ i, p i • A i

theorem mix_le {p : τ → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {A B : τ → Op ι} {D : Op ι} (h : ∀ i, A i ≤ B i + D) :
    mixOp p A ≤ mixOp p B + D := by
  apply (Finset.sum_le_sum fun i _ => smul_le_smul_of_nonneg_left (h i) (hp i)).trans_eq
  simp only [smul_add,Finset.sum_add_distrib,← Finset.sum_smul,hs,one_smul,mixOp]

theorem mix_error {p : τ → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {r : ℝ} {T : Op ι} {A B : τ → Op ι} (h : ∀ i, RelErr r T (A i) (B i)) :
    RelErr r T (mixOp p A) (mixOp p B) :=
  ⟨mix_le hp hs (fun i => (h i).1),mix_le hp hs (fun i => (h i).2)⟩

theorem record_mean {p : τ → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {T : Op ι} {m : ℕ} {δ : ℝ} {n : τ → ℕ} {A B : τ → List Bool → Op ι}
    (h : ∀ i bs, bs.length = n i → RecordBound m (coefficientCost m*δ) T (A i bs) (B i bs))
    (hc : mixOp p (fun i => coinMean (n i) (B i)) = T) :
    Close (recordRate m (coefficientCost m*δ)) (mixOp p (fun i => coinMean (n i) (A i))) T := by
  have he := mix_error hp hs fun i => coin_error (n i) (A i) (B i)
    (fun bs hbs => (h i bs hbs).2.2.2.2.2)
  rw [hc] at he
  exact rel_close.mp he

theorem cancelled_mean {p : τ → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {m : ℕ} {δ : ℝ} {n : τ → ℕ} {A B : τ → List Bool → Op ι}
    (xs : List (Op ι × Op ι))
    (h : ∀ i bs, bs.length = n i →
      RecordBound m (coefficientCost m*δ) (xs.map Prod.fst).prod (A i bs) (B i bs))
    (hc : mixOp p (fun i => coinMean (n i) (B i)) =
      coinMean xs.length (oriented xs) + losses m [] xs) :
    Close (recordRate m (coefficientCost m*δ)) (mixOp p (fun i => coinMean (n i) (A i)))
      (xs.map Prod.fst).prod :=
  record_mean hp hs h (hc.trans (cancel_record m xs))


end TwoD.B
