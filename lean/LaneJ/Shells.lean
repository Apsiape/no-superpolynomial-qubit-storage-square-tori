import LaneJ.Marked
import LaneJ.Expanded
import LaneJ.Ledger

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {s t u v : Finset S} {A B X Y : Alg d}

open Real
set_option maxHeartbeats 1000000
variable {q b M N : ℝ} {k j : ℕ} {D E : ℕ → Finset S}


theorem shell_cost (hq : 0 ≤ q) (hb : 0 ≤ b) {i : ℕ}
    (h₁ : ‖X-keep d (D i) X‖ ≤ b*exp (-(q+2)*(i:ℝ)))
    (h₂ : ‖X-keep d (D (i+1)) X‖ ≤ b*exp (-(q+2)*(↑(i+1):ℝ))) :
    exp (q*(↑(i+1):ℝ))*‖keep d (D (i+1)) X-keep d (D i) X‖ ≤
      (2*exp q*b)*exp (-2)^i := by
  have ht : ‖keep d (D (i+1)) X-keep d (D i) X‖ ≤ 2*b*exp (-(q+2)*(i:ℝ)) := by
    rw [show keep d (D (i+1)) X-keep d (D i) X =
      (X-keep d (D i) X)-(X-keep d (D (i+1)) X) by abel]
    have h3 := h₂.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (show
      -(q+2)*(↑(i+1):ℝ) ≤ -(q+2)*i by push_cast; linarith)) hb)
    exact (norm_sub_le ..).trans (by linarith)
  apply (mul_le_mul_of_nonneg_left ht (exp_pos _).le).trans_eq
  rw [← exp_nat_mul]
  conv_lhs => rhs; rw [mul_comm]
  rw [← mul_assoc,← exp_add]
  push_cast
  rw [show q*((i:ℝ)+1)+ -(q+2)*i = q+i*(-2) by ring,exp_add]
  ring

theorem collect_shells (hD : Monotone D) (hq : 0 ≤ q) (hb : 0 ≤ b) (hx : ‖X‖ ≤ M)
    (m : ℕ) (hs : ∀ i ≥ m, ‖X - keep d (D i) X‖ ≤ b*exp (-(q+2)*(i:ℝ)))
    (i : ℕ) (hi : m ≤ i) :
    Expanded d D q (keep d (D i) X)
      (exp (q*(m:ℝ))*M + (2*exp q*b)*∑ j ∈ Finset.range i, exp (-2)^j) := by
  induction i,hi using Nat.le_induction with
  | base =>
    apply Expanded.relax (.single m (keep_support _ _))
    exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left ((keep_bound _ _).trans hx) (exp_pos _).le) (by positivity)
  | succ i hi ih =>
    let Z := keep d (D (i+1)) X-keep d (D i) X
    have hz : Supported d (D (i+1)) Z :=
      sup_sub (keep_support ..) (supported_mono (hD (by omega : i ≤ i+1)) (keep_support ..))
    have he := Expanded.relax (Expanded.single (s := D) (q := q) (i+1) hz)
      (shell_cost hq hb (hs i hi) (hs (i+1) (by omega)))
    have ha := ih.add he
    rw [add_sub_cancel] at ha
    rw [Finset.sum_range_succ,mul_add,← add_assoc]
    exact ha

theorem from_shells (hD : Monotone D) (hq : 0 ≤ q) (hb : 0 ≤ b) (hx : ‖X‖ ≤ M)
    (m : ℕ) (hs : ∀ i ≥ m, ‖X - keep d (D i) X‖ ≤ b*exp (-(q+2)*(i:ℝ)))
    (hX : ∃ i, Supported d (D i) X) :
    Expanded d D q X (exp (q*(m:ℝ))*M + 4*exp q*b) := by
  obtain ⟨i,hi⟩ := hX
  have hu := collect_shells hD hq hb hx m hs (max m i) (le_max_left ..)
  rw [keep_fixed (supported_mono (hD (le_max_right m i)) hi)] at hu
  have hh : exp (-2) ≤ 1/2 := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 2])
  obtain ⟨hg,ht⟩ := short_geom (exp_pos _).le hh
  apply hu.relax
  refine add_le_add le_rfl ?_
  have he := (hg.sum_le_tsum (Finset.range (max m i)) (fun j _ => by positivity)).trans ht
  exact (mul_le_mul_of_nonneg_left he (show 0 ≤ 2*exp q*b by positivity)).trans_eq (by ring)

end TwoD.J
