import LaneJ.Purify

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {R : Type} [Fintype R]

def evalSq (ρ A : Op ι) : ℝ := (trace (ρ * (Aᴴ * A))).re
def rms (ρ A : R → Op ι) : ℝ := Real.sqrt (∑ i, evalSq (ρ i) (A i))

theorem eval_amp (W A : Op ι) : evalSq (W*Wᴴ) A = rightNorm W A ^ 2 := by
  rw [rightNorm,hs_sq,hsSq,conjTranspose_mul,evalSq,mul_assoc W Wᴴ,trace_mul_comm W]
  simp only [mul_assoc]

theorem factor_state {ρ : Op ι} (hp : ρ.PosSemidef) : ∃ W, ρ = W * Wᴴ := by
  obtain ⟨a,ha⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
  exact ⟨aᴴ,by rw [conjTranspose_conjTranspose]; exact ha⟩

theorem eval_pos {ρ : Op ι} (hp : ρ.PosSemidef) (A : Op ι) : 0 ≤ evalSq ρ A := by
  obtain ⟨W,rfl⟩ := factor_state hp
  rw [eval_amp]
  exact sq_nonneg _

theorem rms_sq {ρ : R → Op ι} (hp : ∀ i, (ρ i).PosSemidef) (A : R → Op ι) :
    rms ρ A ^ 2 = ∑ i, evalSq (ρ i) (A i) :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => eval_pos (hp i) _)

def packets (W : R → Op ι) :
    (R → Op ι) →ₗ[ℂ] PiLp 2 (fun _ : R => EuclideanSpace ℂ (ι × ι)) where
  toFun A := WithLp.toLp 2 fun i => vecHS (A i * W i)
  map_add' A B := by ext i; simp [add_mul]
  map_smul' c A := by ext i; simp

theorem packets_norm (W A : R → Op ι) :
    ‖packets W A‖ = rms (fun i => W i * (W i)ᴴ) A := by
  rw [PiLp.norm_eq_of_L2]
  simp only [packets,LinearMap.coe_mk,AddHom.coe_mk,WithLp.ofLp_toLp,
    vecHS_norm,rms,eval_amp,rightNorm]

theorem rms_add {ρ : R → Op ι} (hp : ∀ i, (ρ i).PosSemidef) (A B : R → Op ι) :
    rms ρ (A+B) ≤ rms ρ A + rms ρ B := by
  choose W hw using fun i => factor_state (hp i)
  rw [funext hw,← packets_norm,← packets_norm,← packets_norm,map_add]
  exact norm_add_le _ _

theorem rms_flip {ρ : R → Op ι} (hp : ∀ i, (ρ i).PosSemidef) (A B : R → Op ι) :
    rms ρ (A-B) = rms ρ (B-A) := by
  choose W hw using fun i => factor_state (hp i)
  rw [funext hw,← packets_norm,← packets_norm,map_sub,map_sub,norm_sub_rev]

theorem rms_mul {ρ A : R → Op ι} (hp : ∀ i, (ρ i).PosSemidef) (ha : ∀ i, ‖A i‖ ≤ 1)
    (B : R → Op ι) : rms ρ (A*B) ≤ rms ρ B := by
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨W,hw⟩ := factor_state (hp i)
  rw [hw,eval_amp,eval_amp,Pi.mul_apply,rightNorm,rightNorm,mul_assoc]
  apply pow_le_pow_left₀ (hs_nn _)
  exact (hs_left _ _).trans (mul_le_of_le_one_left (hs_nn _) (ha i))

/- Track three distances on the same controlled vector. Both products are
   evaluated in their own order before applying disjointness. -/
def gap (ρ X Y A B : R → Op ι) :=
  rms ρ (X*Y - B*A) - rms ρ (X-A) - rms ρ (Y-B)

theorem final_gap {ρ X Y A B : R → Op ι} (hp : ∀ i, (ρ i).PosSemidef)
    (hx : ∀ i, ‖X i‖ ≤ 1) (hb : ∀ i, ‖B i‖ ≤ 1) (hc : ∀ i, Commute (X i) (B i)) :
    gap ρ X Y A B ≤ 0 := by
  have he : X*B = B*X := funext fun i => (hc i).eq
  have hs : X*Y - B*A = X*(Y-B) + B*(X-A) := by rw [mul_sub,mul_sub,he]; abel
  unfold gap
  rw [hs]
  linarith [rms_add hp (X*(Y-B)) (B*(X-A)),rms_mul hp hx (Y-B),rms_mul hp hb (X-A)]

theorem rms_compare {ρ A B C D : R → Op ι} (hp : ∀ i, (ρ i).PosSemidef) {e : ℝ}
    (ha : rms ρ (A-C) ≤ e) (hb : rms ρ (B-D) ≤ e) :
    |rms ρ (A-B) - rms ρ (C-D)| ≤ 2*e := by
  have m (a b c : R → Op ι) : rms ρ (a-c) ≤ rms ρ (a-b) + rms ρ (b-c) := by
    simpa only [sub_add_sub_cancel] using rms_add hp (a-b) (b-c)
  rw [abs_le]
  constructor
  · linarith [m C A D,m A B D,rms_flip hp A C]
  · linarith [m A C B,m C D B,rms_flip hp B D]

theorem gap_compare {ρ X Y A B X' Y' A' B' : R → Op ι}
    (hp : ∀ i, (ρ i).PosSemidef) {e : ℝ}
    (hx : rms ρ (X-X') ≤ e) (hy : rms ρ (Y-Y') ≤ e)
    (ha : rms ρ (A-A') ≤ e) (hb : rms ρ (B-B') ≤ e)
    (hxy : rms ρ (X*Y-X'*Y') ≤ e) (hba : rms ρ (B*A-B'*A') ≤ e) :
    |gap ρ X Y A B - gap ρ X' Y' A' B'| ≤ 6*e := by
  have h := abs_le.mp (rms_compare hp hxy hba)
  have u := abs_le.mp (rms_compare hp hx ha)
  have v := abs_le.mp (rms_compare hp hy hb)
  unfold gap
  rw [abs_le]
  constructor <;> linarith

theorem gap_transport {n : ℕ} {e Z : ℝ} {a b : ℕ → ℝ} (h0 : Z ≤ a 0 + 6*e)
    (hf : a n ≤ 0) (hl : ∀ i < n, |a i - b i| ≤ 6*(2*e))
    (hr : ∀ i < n, |a (i+1) - b i| ≤ 6*(2*e)) :
    Z ≤ 6*((1+4*(n:ℝ))*e) := by
  have h := transport_cost n (fun i => (Z-a i)/6) e (by linarith) (by
    intro i hi
    linarith [(abs_le.mp (hl i hi)).2,(abs_le.mp (hr i hi)).1])
  linarith

end TwoD.J
