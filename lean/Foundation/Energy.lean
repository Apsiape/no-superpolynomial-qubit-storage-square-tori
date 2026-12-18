import Foundation.Hilbert
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

theorem exp_step (a b : ℝ) (h : a ≤ b) :
    (Real.exp a - Real.exp b)^2 ≤ (a-b)^2 * (Real.exp b)^2 := by
  have h0 := Real.add_one_le_exp (a-b)
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at h0
  rw [← mul_pow, sq_le_sq, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr h)),
      abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (Real.exp_pos _).le)]
  linarith

theorem exp_pair (a b : ℝ) :
    (Real.exp (-a/2) - Real.exp (-b/2))^2 ≤
    (a-b)^2 * ((Real.exp (-a/2))^2 + (Real.exp (-b/2))^2) / 2 := by
  have h1 := sq_nonneg ((a-b)*Real.exp (-a/2))
  have h2 := sq_nonneg ((a-b)*Real.exp (-b/2))
  rcases le_total (-a/2) (-b/2) with h|h
  · linarith [exp_step _ _ h]
  · linarith [exp_step _ _ h]

def realDiag (e : ι → ℝ) : Op ι := diagonal fun i => (e i : ℂ)

theorem diag_comm (e : ι → ℝ) (X : Op ι) (i j : ι) :
    bracket (realDiag e) X i j = ((e i - e j : ℝ) : ℂ) * X i j := by
  rw [bracket, Matrix.sub_apply, realDiag, diagonal_mul, mul_diagonal, Complex.ofReal_sub]
  ring

theorem energy_entry (e : ι → ℝ) (X : Op ι) (i j : ι) :
    let W := realDiag fun i => Real.exp (-e i/2)
    let B := bracket (realDiag e) X
    2 * ‖bracket X W i j‖^2 ≤ ‖(B*W) i j‖^2 + ‖(W*B) i j‖^2 := by
  intro W B
  have hb : bracket X W = - bracket W X := by unfold bracket; abel
  rw [hb, neg_apply, norm_neg]
  dsimp [B, W]
  rw [diag_comm]
  have hdiag (f : ι → ℝ) (A : Op ι) : (A * realDiag f) i j = A i j * f j := mul_diagonal _ _ _ _
  have hdiag' (f : ι → ℝ) (A : Op ι) : (realDiag f * A) i j = f i * A i j := diagonal_mul _ _ _ _
  rw [hdiag, hdiag']
  simp only [diag_comm, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  linarith [mul_le_mul_of_nonneg_right (exp_pair (e i) (e j)) (sq_nonneg ‖X i j‖)]

theorem diagonal_energy (e : ι → ℝ) (X : Op ι) (hx : X.IsHermitian) :
    let W := realDiag fun i => Real.exp (-e i/2)
    hs (bracket X W) ≤ hs (bracket (realDiag e) X * W) := by
  intro W
  let B := bracket (realDiag e) X
  have hd (f : ι → ℝ) : (realDiag f).IsHermitian := by
    unfold IsHermitian realDiag
    simp
  have hb : Bᴴ = -B := by
    simp only [B, bracket, conjTranspose_sub, conjTranspose_mul, hx.eq, (hd e).eq]
    abel
  have he : hs (W*B) = hs (B*W) := by
    rw [← hs_adj (W*B), conjTranspose_mul, hb, (hd _).eq, neg_mul]
    simp only [← vecHS_norm, map_neg, norm_neg]
    rfl
  have h : 2*(hs (bracket X W))^2 ≤ (hs (B*W))^2 + (hs (W*B))^2 := by
    simp only [hs_sq, hs_entries, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => energy_entry e X i j
  rw [he] at h
  change _ ≤ hs (B*W)
  exact le_of_sq_le_sq (by linarith) (hs_nn _)

def rotate (U : Matrix.unitaryGroup ι ℂ) := Unitary.conjStarAlgAut ℂ (Op ι) (star U)

theorem rotate_hs (U : Matrix.unitaryGroup ι ℂ) (X : Op ι) :
    hs (rotate U X) = hs X := by
  rw [rotate, Unitary.conjStarAlgAut_star_apply, hs_unitary_right]
  exact hs_unitary_left (star U) X

theorem rotate_diag {K : Op ι} (hk : K.IsHermitian) :
    rotate hk.eigenvectorUnitary K = realDiag hk.eigenvalues :=
  hk.conjStarAlgAut_star_eigenvectorUnitary

theorem rotate_boltz {K : Op ι} (hk : K.IsHermitian) (s : ℝ) :
    rotate hk.eigenvectorUnitary (boltz s K) =
      realDiag fun i => Real.exp (-s * hk.eigenvalues i) := by
  let U := hk.eigenvectorUnitary
  have hu : IsUnit (U : Op ι) := IsUnit.of_mul_eq_one (U : Op ι)ᴴ U.property.2
  have hU : (U : Op ι)⁻¹ = (U : Op ι)ᴴ := Matrix.inv_eq_left_inv U.property.1
  have hc (A : Op ι) : rotate U (NormedSpace.exp A) = NormedSpace.exp (rotate U A) := by
    have hh := Matrix.exp_conj' (U : Op ι) A hu
    rw [hU] at hh
    rw [rotate, Unitary.conjStarAlgAut_star_apply, Unitary.conjStarAlgAut_star_apply]
    exact hh.symm
  rw [boltz, hc, ← Complex.coe_smul, map_smul]
  change NormedSpace.exp ((_ : ℂ) • rotate hk.eigenvectorUnitary K) = _
  rw [rotate_diag hk, realDiag, ← diagonal_smul, Matrix.exp_diagonal, realDiag]
  congr 1
  funext i
  rw [Pi.coe_exp, Pi.smul_apply, smul_eq_mul, Complex.ofReal_exp, Complex.ofReal_mul,
    Complex.exp_eq_exp_ℂ]

theorem energy_unscaled {K X : Op ι} (hk : K.IsHermitian) (hx : X.IsHermitian) :
    hs (bracket X (boltz (1/2) K)) ≤ hs (bracket K X * boltz (1/2) K) := by
  let U := hk.eigenvectorUnitary
  have hw : rotate U (boltz (1/2) K) = realDiag fun i => Real.exp (-hk.eigenvalues i / 2) := by
    rw [rotate_boltz hk]
    congr 1
    funext i
    congr 1
    ring
  have hx' : (rotate U X).IsHermitian := by
    change star (rotate U X) = _
    rw [← map_star, show star X = X from hx.eq]
  rw [← rotate_hs U (bracket X _), ← rotate_hs U (bracket K X * _)]
  simp only [bracket, map_sub, map_mul, hw, show rotate U K = _ from rotate_diag hk]
  exact diagonal_energy hk.eigenvalues (rotate U X) hx'

theorem energy_control (β : ℝ) {H X : Op ι} (hh : H.IsHermitian) (hx : X.IsHermitian) :
    defect (G β H) X ≤ rightNorm (G β H) (bracket (β • H) X) := by
  have hk : (β • H).IsHermitian := hh.smul (show IsSelfAdjoint β by simp [IsSelfAdjoint])
  have he := energy_unscaled hk hx
  have h : boltz (1/2) (β • H) = boltz (β/2) H := by
    unfold boltz
    rw [smul_smul, show -(1/2:ℝ)*β = -(β/2) by ring]
  rw [h] at he
  unfold defect rightNorm G
  rw [show ∀ (r : ℝ) (Y : Op ι), bracket X (r • Y) = r • bracket X Y by
        intros; rw [bracket, bracket, mul_smul_comm, smul_mul_assoc, smul_sub],
      mul_smul_comm, hs_real_smul, hs_real_smul]
  exact mul_le_mul_of_nonneg_left he (abs_nonneg _)

end TwoD
