import LaneB.Majorant
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

theorem barrier_bounds {z : ℂ} (hz : z.re ∈ Set.Icc 0 (1/2)) :
    Real.cosh z.im * Real.sqrt ‖middle z‖ / 8 ≤ (barrier z).re ∧
    ‖barrier z‖ ≤ 4 * Real.cosh z.im * Real.sqrt ‖middle z‖ := by
  have hw : |(z-1/4).re| ≤ 1/4 := by
    norm_num [Complex.sub_re,abs_le]
    constructor <;> linarith [hz.1,hz.2]
  have hh := cosine_bounds hw
  rw [show (z-1/4).im = z.im by simp] at hh
  obtain ⟨h1,h2,h3⟩ := hh
  obtain ⟨h4,h5,h6⟩ := sqrt_bounds (middle_nn hz)
  have h7 := Real.cosh_pos z.im
  rw [barrier,Complex.mul_re,norm_mul]
  constructor
  · have hm := (le_abs_self ((Complex.cos (z-1/4)).im * (middle z).sqrt.im)).trans
      (by rw [abs_mul]; exact mul_le_mul h2 h4 (abs_nonneg _) (by positivity) :
        _ ≤ Real.cosh z.im / 4 * (middle z).sqrt.re)
    have hn := mul_le_mul_of_nonneg_right h1 ((abs_nonneg _).trans h4)
    linarith [mul_le_mul_of_nonneg_left h5 h7.le]
  · exact (mul_le_mul h3 h6 (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem barrier_positive {z : ℂ} (hz : z.re ∈ Set.Icc 0 (1/2)) :
    0 ≤ (barrier z).re :=
  le_trans (div_nonneg (mul_nonneg (Real.cosh_pos _).le (Real.sqrt_nonneg _)) (by norm_num))
    (barrier_bounds hz).1

theorem barrier_edge {z : ℂ} (hz : z.re ∈ Set.Icc 0 (1/2)) :
    Real.exp |z.im| * |z.im| / 16 ≤ (barrier z).re := by
  have h1 : Real.exp |z.im| ≤ 2 * Real.cosh z.im := by
    have he : Real.cosh |z.im| = Real.cosh z.im := by
      rcases le_total 0 z.im with h|h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h,Real.cosh_neg]
    rw [← he,Real.cosh_eq]
    linarith [Real.exp_pos (-|z.im|)]
  have h2 : |z.im| ≤ Real.sqrt ‖middle z‖ := by
    apply Real.le_sqrt_of_sq_le
    rw [middle,norm_mul,pow_two]
    have hu := Complex.abs_im_le_norm ((1:ℂ)/2-z)
    simp only [Complex.sub_im,Complex.div_ofNat_im,Complex.one_im,zero_div,zero_sub,abs_neg] at hu
    exact mul_le_mul (Complex.abs_im_le_norm _) hu (abs_nonneg _) (norm_nonneg _)
  apply le_trans _ (barrier_bounds hz).1
  linarith [mul_le_mul h1 h2 (abs_nonneg _) (by have := Real.cosh_pos z.im; positivity)]

def width (x : ℝ) := min x (1/2-x)

theorem width_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 (1/2)) : 0 < width x :=
  lt_min hx.1 (sub_pos.mpr hx.2)

theorem width_disk {x : ℝ} (hx : x ∈ Set.Ioo 0 (1/2)) {z : ℂ}
    (hz : z ∈ Metric.ball (x:ℂ) (width x / 2)) :
    z.re ∈ Set.Ioo 0 (1/2) ∧ |z.im| ≤ 1 ∧ ‖middle z‖ ≤ 2*width x := by
  have h1 := min_le_left x (1/2-x)
  have h2 := min_le_right x (1/2-x)
  change width x ≤ x at h1
  change width x ≤ 1/2-x at h2
  have hd := Metric.mem_ball.mp hz
  rw [dist_eq_norm] at hd
  have hr := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hd)
  rw [Complex.sub_re,Complex.ofReal_re] at hr
  refine ⟨⟨by linarith [hx.1],by linarith [hx.2]⟩,?_,?_⟩
  · have hi := (Complex.abs_im_le_norm _).trans_lt hd
    rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at hi
    linarith
  · have he := norm_le_norm_sub_add z (x:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1] at he
    have hf := norm_sub_le_norm_sub_add_norm_sub ((1:ℂ)/2) x z
    rw [norm_sub_rev (x:ℂ),show (1:ℂ)/2-x = ↑((1:ℝ)/2-x) by push_cast; rfl,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hx.2)] at hf
    rw [middle,norm_mul]
    rcases le_total x (1/2-x) with h|h
    · have hw : width x = x := min_eq_left h
      apply (mul_le_of_le_one_right (norm_nonneg _) (by linarith : ‖(1:ℂ)/2-z‖ ≤ 1)).trans
      linarith [hx.1]
    · have hw : width x = 1/2-x := min_eq_right h
      apply (mul_le_of_le_one_left (norm_nonneg _) (by linarith : ‖z‖ ≤ 1)).trans
      linarith [hx.2]

end TwoD.B
