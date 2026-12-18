import LaneJ.TwoCuts
import LaneJ.Repair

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
variable {T : Trial d} {m : Auxiliary d} {F G₀ P Z : Alg d}

variable {v : Visible} {z Q q δ ε u : ℝ}


def localErr (δ : ℝ) (k : ℕ) := 21*fastErr k + δ
def localCost (A B : ℝ) := 4*ampCost A B+1
def lateCharge (A B : ℝ) (k : ℕ) := 2*exp (2*(localCost A B*k))

theorem slow_nonneg (ha : 0 ≤ A) (hb : 1 ≤ B) (k : ℕ) : 0 ≤ slowLog A B k := by
  have hm : 0 ≤ rateCost A B := zero_le_one.trans (large_rate ha hb)
  unfold slowLog ampCost growth; positivity

theorem three_small (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    (1-7*ε ≤ (1-ε)^2*(1-ε)) ∧ ((1+ε)^2*(1+ε) ≤ 1+7*ε) := by
  have h₂ : ε^2 ≤ ε := by nlinarith
  have h₃ : ε^3 ≤ ε^2 := by nlinarith [mul_le_mul_of_nonneg_left h₂ hε]
  constructor <;> nlinarith

theorem three_large (_hε : 0 ≤ ε) (hε' : ε ≤ 1/2) (hk : 1 ≤ (k:ℝ)) :
    exp (-(localCost A B*k)) ≤ exp (-slowLog A B k)^2*(1-ε) ∧
    exp (slowLog A B k)^2*(1+ε) ≤ exp (localCost A B*k) := by
  have ht : 2 ≤ exp k := by linarith [add_one_le_exp (k:ℝ)]
  have hu : exp (-(k:ℝ)) ≤ 1/2 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith
  rw [show localCost A B*k = slowLog A B k + slowLog A B k + k by
    unfold localCost slowLog; ring]
  rw [neg_add,neg_add,exp_add,exp_add,exp_add (slowLog A B k+slowLog A B k),
    exp_add (slowLog A B k),pow_two,pow_two]
  exact ⟨mul_le_mul_of_nonneg_left (by linarith) (by positivity),
         mul_le_mul_of_nonneg_left (by linarith) (by positivity)⟩

theorem from_first_marginal (h₀ : RangeOK h r k) (ha : 0 ≤ A) (hb : 1 ≤ B)
    (hδ : 0 ≤ δ) (hp : v.split.PosSemidef) (hM : Marginals h r T m P v)
    (hc : CutTests h r T m P (3*fastErr k) (slowLog A B k)) (hr : r ≤ 60*h) :
    Close (localErr δ k) v.actual v.split := by
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by have := h₀.large; omega)
  have he := fast_small hk
  have he' : 0 ≤ 3*fastErr k := by unfold fastErr; positivity
  have hx := hM _ _ he' (by linarith) (slow_nonneg ha hb k) hc
  rw [trialLo,trialHi,ite_eq_left hr,ite_eq_left hr] at hx
  obtain ⟨hl,hu⟩ := three_small he' (by linarith)
  apply window_mono hp hx <;> unfold localErr <;> linarith

theorem from_second_marginal (h₀ : RangeOK h r k) (ha : 0 ≤ A) (hb : 1 ≤ B)
    (hp : v.split.PosSemidef) (hM : Marginals h r T m P v)
    (hc : CutTests h r T m P (3*fastErr k) (slowLog A B k)) (hr : 60*h < r) :
    orderWindow (exp (-(localCost A B*k))) (exp (localCost A B*k)) v.actual v.split := by
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by have := h₀.large; omega)
  have he := fast_small hk
  have he' : 0 ≤ 3*fastErr k := by unfold fastErr; positivity
  have hx := hM _ _ he' (by linarith) (slow_nonneg ha hb k) hc
  rw [trialLo,trialHi,ite_eq_right (not_le.mpr hr),ite_eq_right (not_le.mpr hr)] at hx
  obtain ⟨hl,hu⟩ := three_large (A := A) (B := B) he' (by linarith) hk
  exact window_mono hp hx hl hu

theorem correct_extend (hδ : Correct v δ) (hp : v.split.PosSemidef) (he : δ ≤ ε) :
    Correct v ε := by
  obtain ⟨R,hr⟩ := hδ
  exact ⟨R,window_mono hp (A := 1-δ) (B := 1+δ) hr (by linarith) (by linarith)⟩

end TwoD.J
