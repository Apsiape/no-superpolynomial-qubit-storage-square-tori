import LaneB.Generators
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

def diffKernel (w s : ℝ) := (-1/2:ℝ) * Real.exp ((s-1)*w/2)

theorem diff_mul (w : ℝ) :
    (∫ s : ℝ in 0..1, diffKernel w s) * w = Real.exp (-w/2) - 1 := by
  have hd (s : ℝ) : HasDerivAt (fun t => -Real.exp ((t-1)*w/2)) (diffKernel w s * w) s := by
    convert! ((((hasDerivAt_id' s).sub_const 1).mul_const w).div_const 2).exp.neg using 1
    unfold diffKernel
    ring
  have hc : Continuous (fun t => diffKernel w t * w) := by unfold diffKernel; fun_prop
  rw [← intervalIntegral.integral_mul_const,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hd s) (hc.intervalIntegrable _ _)]
  simp; ring

theorem diff_integral (w : ℝ) :
    (∫ s : ℝ in 0..1, (diffKernel w s : ℂ)) = cutA w + Real.exp (-w/2) * cutB w := by
  rw [intervalIntegral.integral_ofReal, symbol_cancel]
  split
  · next hw =>
    subst w
    simp [diffKernel]
  · next hw =>
    rw [eq_div_iff (Complex.ofReal_ne_zero.mpr hw),← Complex.ofReal_mul,diff_mul]
    simp

theorem bridge_boltz (H V : Op ι) (s : ℝ) :
    bridge ((-1/2:ℝ) • H) ((-1/2:ℝ) • H) ((-1/2:ℝ) • V) s =
    (-1/2:ℝ) • (boltz ((1-s)/2) H * V * boltz (s/2) H) := by
  rw [bridge,boltz,boltz,smul_smul,smul_smul, mul_smul_comm,smul_mul_assoc,
    show (1-s)*(-1/2) = -((1-s)/2) by ring, show s*(-1/2) = -(s/2) by ring]

theorem bridge_entry {H : Op ι} (h : H.IsHermitian) (V : Op ι) (i j : ι) (s : ℝ) :
    modeL h.eigenvectorUnitary i j
      (bridge ((-1/2:ℝ) • H) ((-1/2:ℝ) • H) ((-1/2:ℝ) • V) s) =
    (diffKernel (h.eigenvalues i-h.eigenvalues j) s : ℂ) *
      (rotate h.eigenvectorUnitary V i j * Real.exp (-h.eigenvalues j/2)) := by
  rw [bridge_boltz,← Complex.coe_smul,map_smul,smul_eq_mul]
  change (↑(-1/2:ℝ) : ℂ) *
    rotate h.eigenvectorUnitary (boltz _ H * V * boltz _ H) i j = _
  rw [map_mul,map_mul,rotate_boltz h,rotate_boltz h,realDiag,realDiag,
    mul_diagonal,diagonal_mul,diffKernel]
  have he (a b : ℝ) :
      Real.exp (-((1-s)/2)*a) * Real.exp (-(s/2)*b) =
      Real.exp ((s-1)*(a-b)/2) * Real.exp (-b/2) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1; ring
  have hc := congrArg Complex.ofReal (he (h.eigenvalues i) (h.eigenvalues j))
  simp only [Complex.ofReal_mul] at hc
  rw [Complex.ofReal_mul]
  linear_combination (↑(-1/2:ℝ) : ℂ) * rotate h.eigenvectorUnitary V i j * hc

theorem duhamel_eq {H : Op ι} (h : H.IsHermitian) (V : Op ι) :
    duhamel ((-1/2:ℝ) • H) ((-1/2:ℝ) • V) =
    adCalc H cutA V * boltz (1/2) H + boltz (1/2) H * adCalc H cutB V := by
  let U := h.eigenvectorUnitary
  apply (rotate U).injective
  change rotate U _ = rotate U _
  rw [map_add,map_mul,map_mul,rotate_boltz h,realDiag]
  ext i j
  rw [Matrix.add_apply,mul_diagonal,diagonal_mul,mode_calc h,mode_calc h]
  change modeL U i j (duhamel _ _) = _
  rw [duhamel,← (modeL U i j).intervalIntegral_comp_comm
    ((bridge_cont _ _ _).intervalIntegrable _ _)]
  dsimp only [U]
  simp_rw [bridge_entry h]
  rw [intervalIntegral.integral_mul_const,diff_integral]
  have he (a b : ℝ) : Real.exp (-(a-b)/2) * Real.exp (-b/2) = Real.exp (-a/2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hc := congrArg Complex.ofReal (he (h.eigenvalues i) (h.eigenvalues j))
  rw [Complex.ofReal_mul] at hc
  simp only [show ∀ x : ℝ, -(1/2)*x = -x/2 by intro x; ring]
  linear_combination cutB (h.eigenvalues i-h.eigenvalues j) * rotate h.eigenvectorUnitary V i j * hc

theorem half_deriv {K V : Op ι} (hk : K.IsHermitian) (hv : V.IsHermitian) (s : ℝ) :
    HasDerivAt (fun t => boltz (1/2) (K+t • V))
      (genA K V s * boltz (1/2) (K+s • V) + boltz (1/2) (K+s • V) * genB K V s) s := by
  rw [genA,genB,← duhamel_eq (segment_herm hk hv s)]
  have e (t : ℝ) : (-1/2:ℝ) • (K+t • V) = (-1/2:ℝ) • K + t • ((-1/2:ℝ) • V) := by
    rw [smul_add,smul_comm t]
  simp only [boltz,← neg_div,e]
  exact exp_deriv _ _ _

end TwoD.B
