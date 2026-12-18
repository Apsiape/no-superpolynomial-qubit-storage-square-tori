import LaneB.Slope
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

def wave (H : Op ι) (t : ℝ) : Op ι := NormedSpace.exp (t • (Complex.I • H))

def evolve (H : Op ι) (X : Op ι) (t : ℝ) := wave H t * X * wave H (-t)

theorem wave_eq (H : Op ι) (t : ℝ) : wave H t = ce H (t * Complex.I) := by
  rw [wave, ← Complex.coe_smul, smul_smul]; rfl

theorem wave_zero (H : Op ι) : wave H 0 = 1 := by simp [wave,NormedSpace.exp_zero]

theorem evolve_zero (H X : Op ι) : evolve H X 0 = X := by simp [evolve,wave_zero]

theorem wave_unitary {H : Op ι} (h : H.IsHermitian) (t : ℝ) :
    wave H t ∈ unitary (Op ι) := by rw [wave_eq]; exact ce_unitary h t

theorem evolve_norm {H : Op ι} (h : H.IsHermitian) (X : Op ι) (t : ℝ) :
    ‖evolve H X t‖ = ‖X‖ := by
  let U : unitary (Op ι) := ⟨_,wave_unitary h t⟩
  let V : unitary (Op ι) := ⟨_,wave_unitary h (-t)⟩
  rw [evolve, CStarRing.norm_mul_coe_unitary _ V, CStarRing.norm_coe_unitary_mul U]

theorem wave_deriv (H : Op ι) (t : ℝ) :
    HasDerivAt (wave H) ((Complex.I • H) * wave H t) t :=
  hasDerivAt_exp_smul_const' (Complex.I • H) t

theorem wave_deriv_neg (H : Op ι) (t : ℝ) :
    HasDerivAt (fun u => wave H (-u)) (-(wave H (-t) * (Complex.I • H))) t := by
  have he : HasDerivAt (wave H) (wave H (-t) * (Complex.I • H)) (-t) :=
    hasDerivAt_exp_smul_const (Complex.I • H) (-t)
  simpa [Function.comp_def] using he.scomp t (hasDerivAt_id' t).neg

theorem evolve_deriv (H X : Op ι) (t : ℝ) :
    HasDerivAt (evolve H X) (Complex.I • bracket H (evolve H X t)) t := by
  convert! ((wave_deriv H t).mul_const X).mul (wave_deriv_neg H t) using 1
  simp only [evolve, bracket, mul_neg, smul_mul_assoc, mul_smul_comm, mul_assoc,
    smul_add, smul_neg, sub_eq_add_neg]

theorem wave_diag {H : Op ι} (h : H.IsHermitian) (t : ℝ) :
    rotate h.eigenvectorUnitary (wave H t) =
    diagonal fun i => Complex.exp (t * Complex.I * h.eigenvalues i) := by
  let U := h.eigenvectorUnitary
  have hu : IsUnit (U : Op ι) := IsUnit.of_mul_eq_one (U : Op ι)ᴴ U.property.2
  have hU : (U : Op ι)⁻¹ = (U : Op ι)ᴴ := Matrix.inv_eq_left_inv U.property.1
  have hc (A : Op ι) : rotate U (NormedSpace.exp A) = NormedSpace.exp (rotate U A) := by
    have hh := Matrix.exp_conj' (U : Op ι) A hu
    rw [hU] at hh
    rw [rotate, Unitary.conjStarAlgAut_star_apply, Unitary.conjStarAlgAut_star_apply]
    exact hh.symm
  rw [wave_eq, ce, hc, map_smul]
  change NormedSpace.exp ((_ : ℂ) • rotate U H) = _
  rw [rotate_diag h, realDiag, ← diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp,Pi.smul_apply,smul_eq_mul,Complex.exp_eq_exp_ℂ]

theorem evolve_change (H X : Op ι) (a t : ℝ) :
    evolve H X (a*t) = evolve (a • H) X t := by
  have he (u : ℝ) : wave H (a*u) = wave (a • H) u := by
    rw [wave,wave,mul_comm, mul_smul, smul_comm a Complex.I]
  rw [evolve, evolve, he, ← mul_neg, he]

theorem wave_comm_slope {H : Op ι} (hh : H.IsHermitian)
    {f : ℝ → Op ι} {t : ℝ} (h : HasDerivAt f (Complex.I • bracket H (f t)) t) (B : Op ι) :
    UpperSlope (fun u => ‖bracket B (f u)‖) t ‖bracket (bracket B H) (f t)‖ := by
  let Y := fun u => bracket B (f u)
  let F := fun u => evolve H (Y u) (-(u-t))
  have hY : HasDerivAt Y (bracket B (Complex.I • bracket H (f t))) t :=
    (h.const_mul B).sub (h.mul_const B)
  have hh1 := (wave_deriv H (-(t-t))).scomp t ((hasDerivAt_id' t).sub_const t).neg
  have hh2 := (wave_deriv_neg H (-(t-t))).scomp t ((hasDerivAt_id' t).sub_const t).neg
  have hF : HasDerivAt F (Complex.I • bracket (bracket B H) (f t)) t := by
    convert! (hh1.mul hY).mul hh2 using 1
    simp only [Function.comp_apply,Pi.mul_apply,Pi.neg_apply,Y, sub_self, neg_zero,wave_zero,neg_one_smul,one_mul,mul_one,
      neg_neg,bracket, neg_mul,mul_smul_comm,smul_mul_assoc,← smul_sub,
      ← smul_neg, ← smul_add]
    congr 1
    noncomm_ring
  have e : (fun u => ‖F u‖) = fun u => ‖bracket B (f u)‖ :=
    funext fun _ => evolve_norm hh _ _
  have q := slope_norm hF
  rw [e,norm_smul,Complex.norm_I,one_mul] at q
  exact q

end TwoD.B
