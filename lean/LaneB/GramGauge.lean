import LaneB.ColumnTransport
import LaneB.Gauge
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


def gramError (X : Op (ι × κ)) := trOut (Xᴴ*X)-1

theorem gramError_herm (X : Op (ι × κ)) : (gramError X).IsHermitian := by
  rw [gramError,← stack_gram]
  exact (posSemidef_conjTranspose_mul_self _).isHermitian.sub Matrix.isHermitian_one

theorem gramError_norm {C X : Op (ι × κ)} (hc : trOut (Cᴴ*C) = 1)
    {δ : ℝ} (hx : column (X-C) ≤ δ) : ‖gramError X‖ ≤ (2+δ)*δ := by
  have h1 := column_one _ hc
  have h2 := column_add (X-C) C
  rw [sub_add_cancel] at h2
  have h3 := gram_delta X C
  rw [hc] at h3
  exact h3.trans (mul_le_mul (by linarith) hx (norm_nonneg _)
    (by linarith [show 0 ≤ column (X-C) from norm_nonneg _]))

theorem gramError_site {X : Op (Config d × κ)} (x : S) {b k : ℝ} (hb : 0 ≤ b)
    (h : column X ≤ b)
    (h1 : ∀ a c, column (bracket (liftR κ (unitAt d x a c)) X) ≤ k) :
    influence x (gramError X) ≤ (d.dim x:ℝ)^2 * (b * (k+k)) := by
  have he (a c : Local d x) :
      ‖bracket (unitAt d x a c) (gramError X)‖ ≤ b * (k+k) := by
    have hj (U V : Alg d) : bracket U (V-1) = bracket U V := by
      rw [bracket,bracket,mul_sub,sub_mul,mul_one,one_mul,sub_sub_sub_cancel_right]
    rw [gramError,hj]
    apply (gram_column_bound _ _).trans
    rw [unit_adj]
    exact mul_le_mul h (add_le_add (h1 _ _) (h1 _ _))
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) hb
  apply (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => he a c).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Local,Fintype.card_fin,nsmul_eq_mul]
  ring

variable {L : ℕ} {e : Sites (Torus L)} {d₀ z : ℕ} {r J q : ℝ}

def collarSum (e : Sites (Torus L)) (w : Torus L → ℝ) (j : Torus L → ℕ)
    (d₀ : ℕ) (r J : ℝ) (z : ℕ) (q : ℝ) :=
  ∑ x, w x * ((e.dim x:ℝ)^2 * (momentCost (1/2) 0 *
    (commCost d₀ r J z q (j x) + commCost d₀ r J z q (j x))))

def SeparatedColumn (w : Torus L → ℝ) (j : Torus L → ℕ) (e : Sites (Torus L))
    (C : Op (Config e × κ)) :=
  ∀ x, w x ≠ 0 → ∀ Y, Supported e (ballOn {x} (j x)) Y → Commute (liftR κ Y) C

theorem gram_gauge {h k : Interaction e} (hh : Sheet d₀ r J z h)
    (hk : Sheet d₀ r J z k) (hq : 0 ≤ q)
    {w : Torus L → ℝ} (hw : ∀ x, 0 ≤ w x) {j : Torus L → ℕ}
    {C : Op (Config e × κ)} (hc : trOut (Cᴴ*C) = 1) (hs : SeparatedColumn w j e C)
    {δ : ℝ} (hx : column (smearAt (1/2) (orbit (energy h) (energy k) C)-C) ≤ δ) :
    gauge w (gramError (smearAt (1/2) (orbit (energy h) (energy k) C))) ≤
      (2+δ)*δ + collarSum e w j d₀ r J z q := by
  have hn := column_one C hc
  apply add_le_add (gramError_norm hc hx) (Finset.sum_le_sum fun x _ => ?_)
  by_cases he : w x = 0
  · simp [he]
  exact mul_le_mul_of_nonneg_left (gramError_site x (momentCost_nn _ _)
    (column_smear_size (energy_hermitian _) (energy_hermitian _) hn)
      (fun a b => column_site hh hk hq x a b (j x) hn (hs x he))) (hw x)


end TwoD.B
