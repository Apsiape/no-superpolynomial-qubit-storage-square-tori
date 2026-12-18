import LaneA.Modes
import LaneA.Filters
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.A
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000


def tanMap (β : ℝ) (H M : Op ι) :=
  adCalc H (fun w => (Real.tanh (β*w/4) : ℂ)) M

def lossL (β : ℝ) (H M : Op ι) := (2:ℂ)⁻¹ • (M + tanMap β H M)
def lossR (β : ℝ) (H M : Op ι) := (2:ℂ)⁻¹ • (M - tanMap β H M)

theorem loss_total (β : ℝ) (H M : Op ι) : lossL β H M + lossR β H M = M := by
  rw [lossL,lossR,← smul_add,show M + tanMap β H M + (M - tanMap β H M) = M+M by abel,
    ← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2:ℂ)≠0)]

theorem move_sum (H : Op ι) (z : ℂ) (A B : Op ι) :
    move H z (A+B) = move H z A + move H z B := by simp only [move,mul_add,add_mul]
theorem move_scale (H : Op ι) (z c : ℂ) (A : Op ι) :
    move H z (c • A) = c • move H z A := by simp only [move,mul_smul_comm,smul_mul_assoc]

theorem conj_shift (H : Op ι) (β : ℝ) (A : Op ι) :
    G β H * move H (quarter β) A = move H (-quarter β) A * G β H := by
  have he : boltz (β/2) H = ce H (-quarter β) * ce H (-quarter β) := by
    rw [← ce_add,quarter,← Complex.ofReal_neg,← Complex.ofReal_add,ce_real]
    congr 1; ring
  have hi : ce H (-quarter β) * ce H (quarter β) = 1 := by rw [← ce_add,neg_add_cancel,ce_zero]
  have hj : ce H (quarter β) * ce H (-quarter β) = 1 := by rw [← ce_add,add_neg_cancel,ce_zero]
  rw [G,he,smul_mul_assoc,mul_smul_comm,move,move,neg_neg]
  rw [← mul_assoc _ _ (ce H (-quarter β)),← mul_assoc _ _ A,
    mul_assoc _ (ce H (-quarter β)) (ce H (quarter β)),hi,mul_one]
  rw [mul_assoc (ce H (-quarter β)*A), ← mul_assoc (ce H (quarter β)),hj,one_mul]

theorem tan_scalar (x : ℝ) :
    Real.exp x * (1-Real.tanh x) = Real.exp (-x) * (1+Real.tanh x) := by
  rw [Real.tanh_eq]
  field_simp
  ring

theorem rotate_injective (U : Matrix.unitaryGroup ι ℂ) {X Y : Op ι}
    (h : rotate U X = rotate U Y) : X = Y := (rotate U).injective h

theorem loss_shift {H : Op ι} (hh : H.IsHermitian) (β : ℝ) (M : Op ι) :
    move H (quarter β) (lossR β H M) = move H (-quarter β) (lossL β H M) := by
  apply rotate_injective hh.eigenvectorUnitary
  ext i j
  rw [rotate_move hh,rotate_move hh,lossL,lossR,tanMap,map_smul,map_smul,map_add,map_sub,
    Matrix.smul_apply,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,
    rotate_calc hh,smul_eq_mul,smul_eq_mul]
  let w := hh.eigenvalues i - hh.eigenvalues j
  have h0 := congrArg Complex.ofReal (tan_scalar (β*w/4))
  rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sub,
    Complex.ofReal_one,Complex.ofReal_exp,Complex.ofReal_exp,Complex.ofReal_neg] at h0
  have he : quarter β * (w:ℂ) = ((β*w/4:ℝ):ℂ) := by unfold quarter;push_cast; ring
  rw [neg_mul,he]
  unfold w at h0
  linear_combination (norm := ring) (2:ℂ)⁻¹ * rotate hh.eigenvectorUnitary M i j * h0

theorem loss_balance {H : Op ι} (hh : H.IsHermitian) (β : ℝ) (M : Op ι) :
    G β H * lossL β H M = lossR β H M * G β H := by
  have h := loss_shift hh β M
  rw [← show move H (quarter β) (move H (-quarter β) (lossL β H M)) = lossL β H M by
    rw [← move_add,add_neg_cancel,move_zero],conj_shift,← h,← move_add,neg_add_cancel,move_zero]

theorem loss_plus {H : Op ι} (hh : H.IsHermitian) (β : ℝ) (M : Op ι) :
    let W := G β H
    move H (quarter β) (W * lossL β H M) + move H (-quarter β) (W * lossL β H M) =
      move H (-quarter β) M * W := by
  intro W
  rw [move_mul,move_G,conj_shift,loss_balance hh,move_mul,move_G,← add_mul,
    ← move_sum,loss_total]

theorem jump_plus {H : Op ι} (hh : H.IsHermitian) (β : ℝ) (J : Op ι) :
    let W := G β H
    let L := tilt β H J
    move H (quarter β) (W * lossL β H (Jᴴ * J)) +
      move H (-quarter β) (W * lossL β H (Jᴴ * J)) = Lᴴ * W * L := by
  intro W L
  have he : L = move H (quarter β) J := (move_real H (β/4) J).symm
  rw [loss_plus hh,move_mul,he,move_star hh,mul_assoc,← conj_shift,mul_assoc]
  simp [quarter,W]


def jump (c : Convention) (β z : ℝ) (H A : Op ι) :=
  adCalc H (fun w => multiplier β z w c) A

def hat (c : Convention) (β z : ℝ) (H A : Op ι) := tilt β H (jump c β z H A)

theorem rotate_hat {H : Op ι} (hh : H.IsHermitian) (A : Op ι)
    (c : Convention) (β z : ℝ) (i j : ι) :
    rotate hh.eigenvectorUnitary (hat c β z H A) i j =
      tilted β z (hh.eigenvalues i-hh.eigenvalues j) c *
        rotate hh.eigenvectorUnitary A i j := by
  rw [hat,tilt,← move_real,rotate_move hh,jump,rotate_calc hh,← mul_assoc,tilted,Complex.ofReal_exp]
  push_cast
  ring_nf

theorem rot_star (U : Matrix.unitaryGroup ι ℂ) (X : Op ι) :
    rotate U Xᴴ = (rotate U X)ᴴ := map_star (rotate U) X

theorem hat_flip {H A : Op ι} (hh : H.IsHermitian) (ha : A.IsHermitian)
    (c : Convention) (β z : ℝ) :
    hat c β (reflectFreq β c z) H A = phase c • (hat c β z H A)ᴴ := by
  apply rotate_injective hh.eigenvectorUnitary
  ext i j
  rw [rotate_hat hh,map_smul,Matrix.smul_apply,rot_star,conjTranspose_apply,
    rotate_hat hh,star_mul,← conjTranspose_apply,← rot_star,ha.eq,
    ← neg_sub (hh.eigenvalues j), tilted_flip,smul_eq_mul,mul_assoc]
  ring

theorem rotated_flip {H A : Op ι} (hh : H.IsHermitian) (ha : A.IsHermitian)
    (c : Convention) (β z t : ℝ) :
    turn H t (hat c β (reflectFreq β c z) H A) =
      phase c • (turn H t (hat c β z H A))ᴴ := by
  rw [hat_flip hh ha,turn_star hh,turn_eq hh,turn_eq hh,move_scale]

end TwoD.A
