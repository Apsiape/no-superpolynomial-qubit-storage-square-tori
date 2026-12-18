import StatementsD
import LaneA.Balance
import LaneA.Cone
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {S : Type} [Fintype S] [DecidableEq S] {e : Sites S}
set_option linter.unusedSectionVars false

def comparison (a β κ : ℝ) := κ * Real.exp (-(β^2)/(32*a))

def lineRate (a β w : ℝ) := Real.exp (-2*a*w^2-β*w/2)

def surplus (a β κ w : ℝ) := κ*daviesRate β w - comparison a β κ * lineRate a β w

theorem comparison_pos {κ : ℝ} (hk : 0 < κ) (a β : ℝ) : 0 < comparison a β κ :=
  mul_pos hk (Real.exp_pos _)

theorem surplus_nonneg {a κ : ℝ} (ha : 0 < a) (hk : 0 < κ) (β w : ℝ) :
    0 ≤ surplus a β κ w := by
  rw [surplus,sub_nonneg,comparison,lineRate,mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hk.le
  apply le_min
  · rw [Real.exp_le_one_iff]
    rw [← le_sub_iff_add_le]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (8*a*w+β)]
  · rw [Real.exp_le_exp,← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (8*a*w-β)]

theorem davies_flip (β w : ℝ) :
    daviesRate β w = Real.exp (-β*w) * daviesRate β (-w) := by
  rw [daviesRate,daviesRate,mul_min_of_nonneg _ _ (Real.exp_pos _).le,
    mul_one,← Real.exp_add,mul_neg,add_neg_cancel,Real.exp_zero,min_comm]

theorem line_flip (a β w : ℝ) :
    lineRate a β w = Real.exp (-β*w) * lineRate a β (-w) := by
  rw [lineRate,lineRate,← Real.exp_add]
  congr 1
  ring

theorem surplus_flip (a β κ w : ℝ) :
    surplus a β κ w = Real.exp (-β*w) * surplus a β κ (-w) := by
  rw [surplus,surplus,davies_flip β w,line_flip a β w]
  ring

theorem gap_mem {H : Op ι} (hh : H.IsHermitian) (i j : ι) :
    hh.eigenvalues i - hh.eigenvalues j ∈ energyGaps H := by
  rw [energyGaps,dite_eq_left hh]
  exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩

theorem gap_neg {H : Op ι} (hh : H.IsHermitian) {w : ℝ} (hw : w ∈ energyGaps H) :
    -w ∈ energyGaps H := by
  rw [energyGaps,dite_eq_left hh] at hw
  obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp hw
  rw [neg_sub]
  exact gap_mem hh j i

theorem component_entry {H : Op ι} (hh : H.IsHermitian) (w : ℝ) (X : Op ι) (i j : ι) :
    rotate hh.eigenvectorUnitary (component H w X) i j =
    if hh.eigenvalues i - hh.eigenvalues j = w then rotate hh.eigenvectorUnitary X i j else 0 := by
  simp [component,A.rotate_calc hh,ite_mul]

theorem component_star {H X : Op ι} (hh : H.IsHermitian) (hx : X.IsHermitian) (w : ℝ) :
    (component H w X)ᴴ = component H (-w) X := by
  apply A.rotate_injective hh.eigenvectorUnitary
  ext i j
  rw [A.rot_star,conjTranspose_apply,component_entry hh,component_entry hh]
  have hr : (rotate hh.eigenvectorUnitary X)ᴴ = rotate hh.eigenvectorUnitary X := by
    rw [← A.rot_star,hx.eq]
  have he : star (rotate hh.eigenvectorUnitary X j i) = rotate hh.eigenvectorUnitary X i j :=
    congrArg (fun Y : Op ι => Y i j) hr
  rw [apply_ite star, he,star_zero, ← neg_sub (hh.eigenvalues j)]
  simp only [neg_inj]

theorem component_move {H : Op ι} (hh : H.IsHermitian) (w : ℝ) (X : Op ι) (z : ℂ) :
    A.move H z (component H w X) = Complex.exp (z*w) • component H w X := by
  apply A.rotate_injective hh.eigenvectorUnitary
  ext i j
  rw [A.rotate_move hh,map_smul,Matrix.smul_apply,component_entry hh,smul_eq_mul]
  split
  · next he => rw [he]
  · simp

theorem calc_components {H : Op ι} (hh : H.IsHermitian) (f : ℝ → ℂ) (X : Op ι) :
    adCalc H f X = ∑ w ∈ energyGaps H, f w • component H w X := by
  apply A.rotate_injective hh.eigenvectorUnitary
  ext i j
  rw [A.rotate_calc hh,map_sum,Matrix.sum_apply]
  simp only [map_smul,Matrix.smul_apply,component_entry hh,smul_eq_mul,mul_ite,mul_zero]
  simp [Finset.sum_ite_eq, gap_mem hh i j]

end TwoD.D
