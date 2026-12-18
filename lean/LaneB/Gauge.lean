import LaneB.EchoCompare
import LaneB.Paths
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


def gauge (w : S → ℝ) (X : Alg d) := ‖X‖ + weighted w X

theorem gauge_dom {w : S → ℝ} (hw : ∀ x, 0 ≤ w x) (X : Alg d) :
    ‖X‖ ≤ gauge w X :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (influence_nn x X))

theorem gauge_nn {w : S → ℝ} (hw : ∀ x, 0 ≤ w x) (X : Alg d) :
    0 ≤ gauge w X := (norm_nonneg _).trans (gauge_dom hw X)

theorem gauge_cont (w : S → ℝ) : Continuous (gauge (d := d) w) := by
  unfold gauge weighted influence bracket
  fun_prop

theorem comm_star (U X : Op ι) : bracket U Xᴴ = -(bracket Uᴴ X)ᴴ := by
  simp [bracket]

theorem gauge_adj (w : S → ℝ) (X : Alg d) : gauge w Xᴴ = gauge w X := by
  simp only [gauge,weighted,influence,comm_star,unit_adj,norm_neg,Matrix.l2_opNorm_conjTranspose]
  exact congrArg (_+·) (Finset.sum_congr rfl fun x _ => congrArg (_*·) (Finset.sum_comm))

theorem gauge_smul (w : S → ℝ) (z : ℂ) (X : Alg d) : gauge w (z • X) = ‖z‖ * gauge w X := by
  simp only [gauge,weighted,influence,bracket,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,
    norm_smul,mul_add,Finset.mul_sum,mul_left_comm ‖z‖]

theorem gauge_zero (w : S → ℝ) : gauge w (0 : Alg d) = 0 := by
  simp [gauge,weighted,influence,bracket]

theorem gauge_one (w : S → ℝ) : gauge w (1 : Alg d) ≤ 1 := by
  simpa [gauge,weighted,influence,bracket] using
    unitary_bound (show (1 : Alg d) ∈ unitary _ from Submonoid.one_mem _)

theorem gauge_neg (w : S → ℝ) (X : Alg d) : gauge w (-X) = gauge w X := by
  simpa using gauge_smul w (-1) X

theorem influence_add (x : S) (X Y : Alg d) :
    influence x (X+Y) ≤ influence x X + influence x Y := by
  unfold influence
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  rw [show ∀ U : Alg d, bracket U (X+Y) = bracket U X + bracket U Y from
    fun U => by unfold bracket; noncomm_ring]
  exact norm_add_le _ _

theorem gauge_add {w : S → ℝ} (hw : ∀ x, 0 ≤ w x) (X Y : Alg d) :
    gauge w (X+Y) ≤ gauge w X + gauge w Y := by
  unfold gauge weighted
  rw [add_add_add_comm ‖X‖,← Finset.sum_add_distrib]
  apply add_le_add (norm_add_le _ _) (Finset.sum_le_sum fun x _ => ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (influence_add x X Y) (hw x)

theorem gauge_sub {w : S → ℝ} (hw : ∀ x, 0 ≤ w x) (X Y : Alg d) :
    gauge w (X-Y) ≤ gauge w X + gauge w Y := by
  simpa only [sub_eq_add_neg,gauge_neg] using gauge_add hw X (-Y)

theorem influence_mul (x : S) (X Y : Alg d) :
    influence x (X*Y) ≤ influence x X * ‖Y‖ + ‖X‖ * influence x Y := by
  unfold influence
  simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  rw [show ∀ U : Alg d, bracket U (X*Y) = bracket U X * Y + X * bracket U Y from
    fun U => by unfold bracket; noncomm_ring]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

theorem gauge_mul {w : S → ℝ} (hw : ∀ x, 0 ≤ w x) (X Y : Alg d) :
    gauge w (X*Y) ≤ gauge w X * gauge w Y := by
  have he : weighted w (X*Y) ≤ weighted w X * ‖Y‖ + ‖X‖ * weighted w Y := by
    unfold weighted
    rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [mul_assoc,mul_left_comm ‖X‖,← mul_add]
    exact mul_le_mul_of_nonneg_left (influence_mul x X Y) (hw x)
  apply (add_le_add (norm_mul_le X Y) he).trans
  have hn (A : Alg d) : 0 ≤ weighted w A :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (influence_nn x A)
  unfold gauge
  nlinarith [mul_nonneg (hn X) (hn Y)]


end TwoD.B
