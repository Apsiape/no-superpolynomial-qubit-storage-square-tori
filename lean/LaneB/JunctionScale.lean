import LaneB.ChannelBand
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


theorem off_axis (j i k d r C : ℝ) (hk : 0 ≤ k) (hi : 0 ≤ i)
    (hd : d ≤ j+i+C) (hr : 1000*(k+i+1) ≤ r) (hr' : r ≤ j+i+2*k+d/50+C) :
    998*(i+k) ≤ 2*j+2*C ∧ d+k ≤ 2*(j+C) := by
  constructor <;> linarith

theorem marginals_entry (j i k d r : ℝ) (hk : 0 ≤ k) (hi : 0 ≤ i)
    (hd : d ≤ j+i+1) (hr : 1000*(k+i+1) ≤ r) (hr' : r ≤ j+i+2*k+d/50+1) :
    998*(i+k) ≤ 2*j+2 := by
  linarith [(off_axis j i k d r 1 hk hi hd hr hr').1]

theorem history (P F U V E : Op ι) (hp : IsUnit P) (hf : IsUnit F) :
    F*P*(P⁻¹*F⁻¹*U*Vᴴ*E*P) = U*Vᴴ*E*P := by
  simp only [← mul_assoc]
  rw [mul_assoc F P,inv_r hp,mul_one,inv_r hf,one_mul]

theorem failure (n : ℕ) (p s : Fin n → ℝ) (t r : ℝ) (ht : 0 ≤ t)
    (hp : ∀ i, 0 ≤ p i) (hs : ∀ i, r ≤ s i)
    (he : (∑ i, p i * Real.exp (t*s i)) ≤ 1) :
    (∑ i, p i) ≤ Real.exp (-t*r) := by
  rw [neg_mul,Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _),Finset.sum_mul]
  exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hs i) ht)) (hp i)).trans he

theorem junction_eventually (C : ℝ) :
    ∀ᶠ h : ℝ in atTop, 2*C*Real.sqrt (Real.log (10+h)) ≤ Real.sqrt h / 2 := by
  filter_upwards [eventually_ge_atTop (10:ℝ),eventually_ge_atTop ((64*C^2)^2)] with h hh hb
  have h0 : 0 < h := by linarith
  have hs : 64*C^2 ≤ Real.sqrt h := (Real.le_sqrt (by positivity) h0.le).mpr hb
  have hs' : Real.sqrt (10+h) ≤ 2*Real.sqrt h := by
    apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    rw [mul_pow,Real.sq_sqrt h0.le]
    linarith
  have hl : Real.log (10+h) ≤ 4*Real.sqrt h := by
    have ht := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.sqrt (10+h))
    rw [Real.log_sqrt (by positivity)] at ht
    linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (Real.log_nonneg (by linarith)),div_pow]
  nlinarith [mul_le_mul_of_nonneg_left hl (sq_nonneg C),
    mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg h)]

theorem junction (C : ℝ) : Tendsto
    (fun h : ℝ => 2*Real.exp (2*C*Real.sqrt (Real.log (10+h))-Real.sqrt h)) atTop (𝓝 0) := by
  have ht : Tendsto (fun h : ℝ => 2*C*Real.sqrt (Real.log (10+h))-Real.sqrt h) atTop atBot := by
    apply tendsto_atBot.mpr
    intro b
    filter_upwards [junction_eventually C,Real.tendsto_sqrt_atTop.eventually
      (eventually_ge_atTop (-2*b))] with h hh hb
    linarith
  simpa using (Real.tendsto_exp_atBot.comp ht).const_mul 2


end TwoD.B
