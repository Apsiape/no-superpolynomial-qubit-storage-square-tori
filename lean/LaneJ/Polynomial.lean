import LaneJ.Ledger

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

open Real

def priceD (C D : ℝ) := C*(1 + exp C*2^(C*D))
def bank (C D N G R : ℝ) := priceD C D * N^2 * (N^(C*D)*G + N^(-R/2))

theorem priceD_le {C : ℝ} (D : ℝ) (hc : 1 ≤ C) : C ≤ priceD C D := by
  exact le_mul_of_one_le_right (by linarith) (by have := exp_pos C; exact le_add_of_nonneg_right (by positivity))

theorem decay_half {N R : ℝ} (hn : 1 ≤ N) :
    N^(-R) = (N^(-R/2))^2 := by
  rw [← rpow_mul_natCast (by linarith : 0 ≤ N)]
  congr 1
  push_cast
  ring

theorem root_cost {C D N G R : ℝ} (hc : 1 ≤ C) (hn : 1 ≤ N) (hg : 0 ≤ G) :
    √(N*(C*N^(-R))) ≤ bank C D N G R := by
  have hc0 : 0 < C := by linarith
  have hn0 : 0 < N := by linarith
  have hd := priceD_le D hc
  apply le_trans _ (show C*N*N^(-R/2) ≤ bank C D N G R from by
    unfold bank
    have hx : N ≤ N^2 := by nlinarith
    exact mul_le_mul (by gcongr; linarith) (le_add_of_nonneg_left (by positivity))
      (by positivity) (mul_nonneg (by linarith) (by positivity)))
  rw [Real.sqrt_le_iff,decay_half hn,mul_pow]
  refine ⟨by positivity,?_⟩
  rw [← mul_assoc,mul_comm N C]
  exact mul_le_mul_of_nonneg_right (by nlinarith [one_le_mul_of_one_le_of_one_le hc hn] : C*N ≤ (C*N)^2) (sq_nonneg _)

theorem plain_root_cost {C D N G R : ℝ} (hc : 1 ≤ C) (hn : 1 ≤ N) (hg : 0 ≤ G) :
    √(C*N^(-R)) ≤ bank C D N G R := by
  have hp : 0 < N := by linarith
  have hc' : 0 < C := by linarith
  exact (Real.sqrt_le_sqrt (le_mul_of_one_le_left (by positivity) hn)).trans (root_cost hc hn hg)

theorem energy_cost {C D N G R : ℝ} (hc : 1 ≤ C) (hd : 0 ≤ D)
    (hn : 1 ≤ N) (hg : 0 ≤ G) :
    C*N*G ≤ bank C D N G R := by
  have hc' : 0 < C := by linarith
  have hp : 0 < N := by linarith
  have he := priceD_le D hc
  have hx : N ≤ N^2 := by nlinarith
  have hN := Real.one_le_rpow hn (mul_nonneg hc'.le hd)
  unfold bank
  apply mul_le_mul (by gcongr; linarith) _ hg (by have ht := hc'.trans_le he; positivity)
  exact (le_mul_of_one_le_left hg hN).trans (le_add_of_nonneg_right (by positivity))

theorem island_cost {C c D N G R : ℝ} (hc : 1 ≤ C) (hc' : 0 < c) (hd : 0 ≤ D)
    (hn : 1 ≤ N) (hg : 0 ≤ G) (hr : 0 ≤ R) (hD : R ≤ c*D) :
    C*N^2*exp (C*(width D N:ℝ))*G + C*N^2*exp (-c*(width D N:ℝ)) ≤ bank C D N G R := by
  have hn0 : 0 < N := by linarith
  have hc0 : 0 < C := by linarith
  have h1 := large_exp hd hn hc0.le
  have h2 := small_exp hd hn hc'.le (show R/2 ≤ c*D by linarith)
  rw [← neg_div] at h2
  unfold bank
  rw [mul_add]
  apply add_le_add
  · calc
      _ ≤ C*N^2 * ((exp C*2^(C*D))*N^(C*D))*G := by gcongr
      _ = (C*(exp C*2^(C*D)))*N^2*(N^(C*D)*G) := by ring
      _ ≤ _ := by unfold priceD; gcongr; linarith
  · have h3 := priceD_le D hc
    have hh := hc0.trans_le h3
    gcongr

theorem bank_total {C D N G R X p : ℝ} (hc : 1 ≤ C) (hn : 1 ≤ N)
    (hg : 0 ≤ G) (hr : R = 4*(p+10)) (hp : 0 < p)
    (h : X ≤ 6*((1+4*N)*(12*bank C D N G R)) + 2*bank C D N G R) :
    X ≤ (512*priceD C D) * N^(4+C*D) * G + (512*priceD C D)*N^(-p) := by
  have hn0 : 0 < N := by linarith
  have hc0 : 0 < priceD C D := by linarith [priceD_le D hc]
  have hb : 0 ≤ bank C D N G R := by unfold bank; positivity
  have hN : N ≤ N^2 := by nlinarith
  apply h.trans
  calc
    _ ≤ (512*N^2) * bank C D N G R := by
      nlinarith only [mul_le_mul_of_nonneg_right hN hb,
        le_mul_of_one_le_left hb hn, hb]
    _ = (512*priceD C D)*N^(4+C*D)*G + (512*priceD C D)*N^(4+ -R/2) := by
      unfold bank
      rw [rpow_add hn0,rpow_add hn0,show (4:ℝ)=((4:ℕ):ℝ) by norm_num,rpow_natCast]
      ring
    _ ≤ _ := by
      apply add_le_add le_rfl
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) (by positivity)

end TwoD.J
