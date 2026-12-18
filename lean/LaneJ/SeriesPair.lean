import LaneJ.Constants

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {S : Type} [Fintype S] [DecidableEq S] {a : Axes S} {d : Sites S}
variable {h r k i s j : ℕ} {e : Track} {w : Removal} {X Y : Alg d}
variable {A B C M N t : ℝ} {D : Drive d}
open Real
set_option maxHeartbeats 1700000

def twice (a : Axes S) (r k : ℕ) (C : ℝ) (X : Alg d) :=
  IsUnit X ∧ Expanded d (fourBalls a r) 12 X (exp (C*k)) ∧
    Expanded d (fourBalls a r) 12 X⁻¹ (exp (C*k))

def swift (a : Axes S) (r k : ℕ) (X : Alg d) :=
  Expanded d (fourBalls a r) 12 (X-1) (exp (-50*k))

theorem charge_pair (h₀ : RangeOK h r k) (ha : 0 ≤ A) (hb : 1 ≤ B)
    (hc : Comparison a h r k w A B X) : twice a r k (growth (rateCost A B)) X := by
  obtain ⟨D,hf,hs⟩ := hc
  have he := early_budget h₀ ha hb hf hs
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by have := h₀.large; omega)
  have hu := full_growth (large_rate ha hb) hk
  refine ⟨hf.unit,?_,?_⟩
  · rw [← hf.terminal]
    exact (full_series (rev := false) he hf.initial hf.eqn).relax hu
  · rw [← hf.terminal]
    have hv : (D.path 0)⁻¹ = 1 := by rw [hf.initial,unit_inv_one]
    exact (full_series (rev := true) (V := fun t => (D.path t)⁻¹)
      (negate_budget he) hv hf.backwards).relax hu

theorem charge_rapid (h₀ : RangeOK h r k) (hb : 1 ≤ B) (hk : rateCost A B ≤ k)
    (hw : steep w = true) (hc : Comparison a h r k w A B X) : swift a r k X := by
  obtain ⟨D,hf,hs⟩ := hc
  have he := late_budget h₀ hb hk hf hs hw
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by have := h₀.large; omega)
  rw [← hf.terminal]
  exact (reduced_series (rev := false) he hf.initial hf.eqn).relax (fast_growth hk')

theorem twice_mono (hx : twice a r k A X) (h : A ≤ B) : twice a r k B X := by
  have he : exp (A*k) ≤ exp (B*k) := by gcongr
  exact ⟨hx.1,hx.2.1.relax he,hx.2.2.relax he⟩

theorem twice_mul (hx : twice a r k A X) (hy : twice a r k B Y) :
    twice a r k (A+B) (X*Y) := by
  refine ⟨hx.1.mul hy.1,?_,?_⟩
  · rw [add_mul,exp_add]
    exact expanded_mul (mono_four ..) (by norm_num) hx.2.1 hy.2.1
  · rw [inv_prod hx.1 hy.1,add_comm A B,add_mul,exp_add]
    exact expanded_mul (mono_four ..) (by norm_num) hy.2.2 hx.2.2

theorem twice_reverse (hx : twice a r k A X) : twice a r k A X⁻¹ := by
  refine ⟨IsUnit.of_mul_eq_one X (inv_left hx.1),hx.2.2,?_⟩
  rw [Matrix.inv_eq_left_inv (inv_right hx.1)]
  exact hx.2.1

end TwoD.J
