import LaneB.Order
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

variable {τ : Type} [Fintype τ]

def pull (V : τ → Matrix κ ι ℂ) (X : Op κ) : Op ι := ∑ j, (V j)ᴴ * X * V j

def pushState (V : τ → Matrix κ ι ℂ) (A : Op ι) : Op κ := ∑ j, V j * A * (V j)ᴴ

theorem pull_dual (V : τ → Matrix κ ι ℂ) (A : Op ι) (X : Op κ) :
    trace (pushState V A * X) = trace (A * pull V X) := by
  simp only [pushState, pull, Matrix.sum_mul, Matrix.mul_sum, trace_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (V j), Matrix.mul_assoc, Matrix.mul_assoc]

theorem pull_one (V : τ → Matrix κ ι ℂ) :
    pull V 1 = ∑ j, (V j)ᴴ * V j := by simp [pull]

theorem pull_mono (V : τ → Matrix κ ι ℂ) {X Y : Op κ} (h : X ≤ Y) :
    pull V X ≤ pull V Y :=
  Finset.sum_le_sum fun j _ => by simpa only [conjTranspose_conjTranspose] using amp_mono (V j)ᴴ h

theorem push_mono (V : τ → Matrix κ ι ℂ) {X Y : Op ι} (h : X ≤ Y) :
    pushState V X ≤ pushState V Y :=
  Finset.sum_le_sum fun j _ => amp_mono (V j) h

theorem pull_adj (V : τ → Matrix κ ι ℂ) (X : Op κ) :
    (pull V X)ᴴ = pull V Xᴴ := by
  simp only [pull, conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem pull_smul (V : τ → Matrix κ ι ℂ) (r : ℝ) (X : Op κ) :
    pull V (r • X) = r • pull V X := by
  simp only [pull, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

theorem square_residual (V : τ → Matrix κ ι ℂ) (X : Op κ) (P : Op ι) :
    ∑ j, (X * V j - V j * P)ᴴ * (X * V j - V j * P) =
      pull V (Xᴴ * X) - (pull V X)ᴴ * P - Pᴴ * pull V X + Pᴴ * pull V 1 * P := by
  rw [pull_adj]
  simp only [pull, Matrix.sub_mul, Matrix.mul_sub, conjTranspose_sub, conjTranspose_mul,
    Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_assoc, Matrix.mul_one, Finset.sum_sub_distrib]
  abel

theorem kadison (V : τ → Matrix κ ι ℂ) (hV : pull V 1 ≤ 1) (X : Op κ) :
    (pull V X)ᴴ * pull V X ≤ pull V (Xᴴ * X) := by
  let P := pull V X
  have ha : 0 ≤ ∑ j, (X * V j - V j * P)ᴴ * (X * V j - V j * P) :=
    Finset.sum_nonneg fun j _ => (posSemidef_conjTranspose_mul_self _).nonneg
  rw [square_residual] at ha
  have hb := amp_mono Pᴴ hV
  rw [conjTranspose_conjTranspose, mul_one] at hb
  have hc := add_nonneg ha (sub_nonneg.mpr hb)
  apply sub_nonneg.mp
  convert hc using 1
  dsimp [P]
  abel

theorem pull_norm (V : τ → Matrix κ ι ℂ) (hV : pull V 1 ≤ 1) (X : Op κ) :
    ‖pull V X‖ ≤ ‖X‖ := by
  apply norm_of_gram _ _ (norm_nonneg _)
  refine (kadison V hV X).trans ((pull_mono V (gram_bound X _ le_rfl)).trans ?_)
  rw [pull_smul]
  exact smul_le_smul_of_nonneg_left hV (sq_nonneg _)

theorem kadison_entry (n : ℕ) (V : Fin n → Matrix κ ι ℂ)
    (h : lePSD (∑ j, (V j)ᴴ * V j) 1) (X : Op κ) :
    lePSD ((pull V X)ᴴ * pull V X) (pull V (Xᴴ * X)) ∧ ‖pull V X‖ ≤ ‖X‖ := by
  have hv : pull V 1 ≤ 1 := by rw [pull_one]; exact psd_iff.mp h
  exact ⟨psd_iff.mpr (kadison V hv X), pull_norm V hv X⟩

theorem pull_herm (V : τ → Matrix κ ι ℂ) {X : Op κ} (h : X.IsHermitian) :
    (pull V X).IsHermitian := by rw [IsHermitian, pull_adj, h.eq]

theorem push_herm (V : τ → Matrix κ ι ℂ) {X : Op ι} (h : X.IsHermitian) :
    (pushState V X).IsHermitian := by
  simp only [IsHermitian, pushState, conjTranspose_sum, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc, h.eq]

theorem pull_HC (V : τ → Matrix κ ι ℂ) (hV : pull V 1 ≤ 1) {X : Op κ} (hx : HC X) :
    HC (pull V X) := ⟨pull_herm V hx.1, (pull_norm V hV X).trans hx.2⟩

theorem adj_HC (R : Channel ι κ) (X : Op κ) (hx : HC X) : HC (adjAct R X) :=
  pull_HC R.K (by rw [pull_one,R.tp]) hx

theorem push_pos (V : τ → Matrix κ ι ℂ) {A : Op ι} (ha : 0 ≤ A) :
    0 ≤ pushState V A := by simpa [pushState] using push_mono V ha

theorem pull_pos (V : τ → Matrix κ ι ℂ) {A : Op κ} (ha : 0 ≤ A) :
    0 ≤ pull V A := by simpa [pull] using pull_mono V ha

end TwoD.B
