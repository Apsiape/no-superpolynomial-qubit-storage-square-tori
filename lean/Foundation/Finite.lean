import Foundation.Products
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

/- Positivity at a single retained position. Both signs of (35) occur. -/
theorem signed_error (T E : Op ι) (δ c : ℝ) (h : Close δ (T+E) T) :
    Close (|c| * δ) (T + c • E) T := by
  unfold Close lePSD at *
  rcases h with ⟨h₁,h₂⟩
  rcases le_total 0 c with hc|hc
  · rw [abs_of_nonneg hc]
    constructor
    · convert h₁.smul hc using 1
      module
    · convert h₂.smul hc using 1
      module
  · rw [abs_of_nonpos hc]
    constructor
    · convert h₂.smul (neg_nonneg.mpr hc) using 1
      module
    · convert h₁.smul (neg_nonneg.mpr hc) using 1
      module

def price (m : ℕ) := 1 + ((m:ℝ)+1)*2^m

theorem single_sector (T E : Op ι) (hT : T.PosSemidef) (m : ℕ)
    (bs : List Bool) (hb : bs.length ≤ m) (δ : ℝ) (hd : 0 ≤ δ)
    (hsmall : δ ≤ (price m)⁻¹) (he : Close δ (T+E) T) :
    (T + recordCoeff m bs • E).PosSemidef ∧
    lePSD (T + recordCoeff m bs • E) ((2:ℝ) • T) := by
  have hp : 0 < price m := by unfold price; positivity
  have hc : |recordCoeff m bs| * δ ≤ 1 := by
    apply (mul_le_mul (record_bound m bs hb) hsmall hd hp.le).trans
    exact le_of_eq (mul_inv_cancel₀ hp.ne')
  have hs := hT.smul (sub_nonneg.mpr hc)
  obtain ⟨lo,hi⟩ := signed_error T E δ (recordCoeff m bs) he
  unfold lePSD at *
  constructor
  · convert lo.add hs using 1
    module
  · convert hi.add hs using 1
    module

theorem product_norm {m : ℕ} (a : Fin m → Op ι) (h : ∀ i, ‖a i‖ ≤ 2) :
    ‖(List.ofFn a).prod‖ ≤ (2:ℝ)^m := by
  induction m with
  | zero =>
    have he := Matrix.l2_opNorm_conjTranspose_mul_self (1 : Op ι)
    rw [conjTranspose_one, one_mul] at he
    simp only [List.ofFn_zero, List.prod_nil, pow_zero]
    nlinarith [sq_nonneg (‖(1:Op ι)‖-1)]
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, pow_succ']
    exact (norm_mul_le _ _).trans (mul_le_mul (h 0)
      (ih _ (fun i => h i.succ)) (norm_nonneg _) (by norm_num))

theorem product_perturbation (m : ℕ) (a b : Fin m → Op ι) (ε : ℝ)
    (h : ∀ i, ‖a i‖ ≤ 2 ∧ ‖b i‖ ≤ 2 ∧ ‖a i-b i‖ ≤ ε) :
    ‖(List.ofFn a).prod - (List.ofFn b).prod‖ ≤ m * (2:ℝ)^(m-1)*ε := by
  induction m with
  | zero => simp
  | succ m ih =>
    let A := (List.ofFn fun i : Fin m => a i.succ).prod
    let B := (List.ofFn fun i : Fin m => b i.succ).prod
    have ha : ‖A‖ ≤ (2:ℝ)^m := product_norm _ fun i => (h i.succ).1
    have he : ‖A-B‖ ≤ m * (2:ℝ)^(m-1)*ε := ih _ _ fun i => h i.succ
    rw [List.ofFn_succ, List.ofFn_succ (f := b), List.prod_cons, List.prod_cons]
    change ‖a 0 * A - b 0 * B‖ ≤ _
    rw [show a 0 * A - b 0 * B = (a 0 - b 0) * A + b 0 * (A-B) by
      rw [sub_mul, mul_sub]; abel]
    have hε := (norm_nonneg _).trans (h 0).2.2
    apply (norm_add_le _ _).trans
    apply ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans _)
    apply (add_le_add (mul_le_mul (h 0).2.2 ha (norm_nonneg _) hε)
      (mul_le_mul (h 0).2.1 he (norm_nonneg _) (by norm_num))).trans
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]
      apply le_of_eq
      ring

theorem relative_block_cost (m : ℕ) (a b : Fin m → Op ι) (ε : ℝ)
    (h : ∀ i, ‖a i‖ ≤ 2 ∧ ‖b i‖ ≤ 2 ∧ ‖a i-b i‖ ≤ price m * ε) :
    ‖(List.ofFn a).prod - (List.ofFn b).prod‖ ≤ (m * (2:ℝ)^(m-1)*price m) * ε := by
  rw [mul_assoc _ (price m)]
  exact product_perturbation m a b _ h

theorem grid_count (L h : ℕ) (hh : 0 < h) (hL : 360000*h ≤ L) :
    ∃ n : ℕ, 0 < n ∧ 200 ∣ n ∧ 600*h*n ≤ L ∧ L ≤ 900*h*n := by
  let q := L / (120000*h)
  have hq : 3 ≤ q := (Nat.le_div_iff_mul_le (by positivity)).mpr (by linarith)
  have hlo : q*(120000*h) ≤ L := Nat.div_mul_le_self _ _
  have hhi : L < (q+1)*(120000*h) := by
    by_contra! hc
    have := (Nat.le_div_iff_mul_le (by positivity : 0 < 120000*h)).mpr hc
    change q+1 ≤ q at this
    omega
  refine ⟨200*q, by omega, dvd_mul_right _ _, by nlinarith, ?_⟩
  nlinarith [Nat.mul_le_mul_right h hq]

theorem forced_size (m small : ℕ) (hs : small ≤ 4) :
    m + 24*m*small + small ≤ m + 96*m + 4 := by nlinarith

theorem separation (h : ℕ) (hh : 1 ≤ h) :
    30*h ≤ 40*h-4 ∧ 30*h ≤ 600*h-160*h-4 := by omega

theorem transport_cost (n : ℕ) (a : ℕ → ℝ) (d : ℝ) (h0 : a 0 ≤ d)
    (h : ∀ i < n, a (i+1) ≤ a i + 4*d) : a n ≤ (1+4*(n:ℝ))*d := by
  induction n with
  | zero => simpa
  | succ n ih =>
    have hi := ih fun i gi => h i (by omega)
    have := h n n.lt_succ_self
    push_cast
    linarith

theorem gram_correct (J T : Op ι)
    (h : T+Tᴴ = -J-J*T-Tᴴ*J-Tᴴ*(1+J)*T) :
    (1+T)ᴴ*(1+J)*(1+T) = 1 := by
  rw [conjTranspose_add, conjTranspose_one]
  calc
    _ = 1 + (T+Tᴴ) + J + J*T + Tᴴ*J + Tᴴ*(1+J)*T := by noncomm_ring
    _ = 1 := by rw [h]; abel

end TwoD
