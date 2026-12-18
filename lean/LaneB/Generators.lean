import LaneB.CutIntegral
import LaneB.Frequency
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

theorem pulse_entry {H : Op ι} (h : H.IsHermitian) (V : Op ι) (i j : ι) (t : ℝ) :
    modeL h.eigenvectorUnitary i j (pulse H V t) =
    primitive (h.eigenvalues i - h.eigenvalues j) t * rotate h.eigenvectorUnitary V i j := by
  have hc : Continuous (evolve H V) :=
    continuous_iff_continuousAt.mpr fun t => (evolve_deriv H V t).continuousAt
  have hg : Continuous (fun u => Complex.I • evolve H V u) := (continuous_const (y := Complex.I)).smul hc
  rw [pulse,← (modeL h.eigenvectorUnitary i j).intervalIntegral_comp_comm
    (hg.intervalIntegrable _ _), primitive,← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [map_smul,smul_eq_mul]
  change Complex.I * rotate h.eigenvectorUnitary (evolve H V s) i j = _
  rw [evolve_rotate h,modes,of_apply,mul_assoc Complex.I (osc _ _)]
  rfl

theorem generator_entry {H : Op ι} (h : H.IsHermitian) (V : Op ι) (i j : ι)
    {y : ℝ} (hy : |y| ≤ 1/2) :
    rotate h.eigenvectorUnitary (cutIntegral y H V) i j =
    symbol y (h.eigenvalues i - h.eigenvalues j) * rotate h.eigenvectorUnitary V i j := by
  change modeL h.eigenvectorUnitary i j (cutIntegral y H V) = _
  rw [cutIntegral,← (modeL h.eigenvectorUnitary i j).integral_comp_comm (pulse_integrable h V hy),
    symbol,← integral_mul_const]
  simp only [map_smul,smul_eq_mul,pulse_entry h,mul_assoc]

theorem generator_A {H : Op ι} (h : H.IsHermitian) (V : Op ι) :
    adCalc H cutA V = cutIntegral 0 H V := by
  apply (rotate h.eigenvectorUnitary).injective
  change rotate h.eigenvectorUnitary _ = rotate h.eigenvectorUnitary _
  ext i j
  rw [mode_calc h,generator_entry h V i j (by norm_num : |(0:ℝ)| ≤ 1/2),symbol_A]

theorem generator_B {H : Op ι} (h : H.IsHermitian) (V : Op ι) :
    adCalc H cutB V = -cutIntegral (1/2) H V := by
  apply (rotate h.eigenvectorUnitary).injective
  change rotate h.eigenvectorUnitary _ = rotate h.eigenvectorUnitary _
  ext i j
  rw [mode_calc h,map_neg,neg_apply,generator_entry h V i j (by norm_num : |(1:ℝ)/2| ≤ 1/2),
    ← neg_mul,symbol_B]

theorem mode_adj (U : Matrix.unitaryGroup ι ℂ) (X : Op ι) :
    rotate U Xᴴ = (rotate U X)ᴴ := map_star (rotate U) X

theorem cut_skew {H V : Op ι} (h : H.IsHermitian) (hv : V.IsHermitian) :
    (adCalc H cutA V)ᴴ = -adCalc H cutA V := by
  let U := h.eigenvectorUnitary
  have he : (rotate U V)ᴴ = rotate U V := by rw [← mode_adj,hv.eq]
  apply (rotate U).injective
  change rotate U _ = rotate U _
  rw [mode_adj,map_neg]
  ext i j
  rw [conjTranspose_apply,neg_apply,mode_calc h,mode_calc h,star_mul',Complex.star_def,
    cutA_real,← Complex.star_def,← conjTranspose_apply,he,← neg_sub (h.eigenvalues i),cutA_odd,neg_mul]

def genA (K V : Op ι) (s : ℝ) := adCalc (K+s • V) cutA V
def genB (K V : Op ι) (s : ℝ) := adCalc (K+s • V) cutB V

theorem segment_herm {K V : Op ι} (hk : K.IsHermitian) (hv : V.IsHermitian)
    (s : ℝ) : (K+s • V).IsHermitian :=
  hk.add (hv.smul (show IsSelfAdjoint s by simp [IsSelfAdjoint]))

theorem genA_cont {K V : Op ι} (hk : K.IsHermitian) (hv : V.IsHermitian) :
    Continuous (genA K V) := by
  unfold genA
  simp_rw [generator_A (segment_herm hk hv _)]
  exact cut_integral_cont (by fun_prop) (segment_herm hk hv) V (by norm_num)

theorem genB_cont {K V : Op ι} (hk : K.IsHermitian) (hv : V.IsHermitian) :
    Continuous (genB K V) := by
  unfold genB
  simp_rw [generator_B (segment_herm hk hv _)]
  exact (cut_integral_cont (by fun_prop) (segment_herm hk hv) V
    (by norm_num : |(1:ℝ)/2| ≤ 1/2)).neg

end TwoD.B
