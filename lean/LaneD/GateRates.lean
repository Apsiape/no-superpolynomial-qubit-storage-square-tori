import LaneD.GateMatch
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.B TwoD.X
open TwoD.J (Mesh vertex volume)
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {F : Interaction e}
variable {d₀ z : ℕ} {r J β C q y : ℝ}

open Real
variable {B : Bounds} {a R W m : ℝ}

theorem wall_rate (B : Bounds) (k : ℕ) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ h : ℕ, 0 < h → wall (shortTime B) (cutMass B (k*h)) ≤ exp (a*h) := by
  obtain ⟨a,ha,hg⟩ := wall_grows B (Nat.cast_nonneg (α:=ℝ) k) (shortTime_pos B).le
  refine ⟨a,ha,fun h hh => ?_⟩
  let x : Sizes k := ⟨h,k*h,0,0,by exact_mod_cast hh,by rw [Nat.cast_mul],
    by simp;positivity,by simp;positivity⟩
  exact (hg x).2

def gateRate (a : ℝ) := 4*a+6
def thinRate (r J : ℝ) (z : ℕ) (a : ℝ) := gateRate a+a+3*flowRate r J z+2

theorem gate_loss (ha : 0 ≤ a) (hm' : m ≤ exp h) (hh : 0 < h)
    (hw : 0 ≤ W) (hw' : W ≤ exp (a*h)) :
    let e := m * panelLoss 6 h (exp (-(gateRate a)*h)) (W*W)
    e < 1 ∧ 2*exp (-(gateRate a)*h) + 4*e ≤ 14*exp (-(h:ℝ)) := by
  have h1 : exp (-(gateRate a)*h) * (W*W) * (W*W) ≤ exp (-6*(h:ℝ)) := by
    calc
      _ ≤ exp (-(gateRate a)*h)*(exp (a*h)*exp (a*h))*(exp (a*h)*exp (a*h)) := by gcongr
      _ = _ := by simp only [← exp_add,gateRate];congr 1;ring
  have h2 : W*W*exp (-(gateRate a)*h) ≤ exp (-6*(h:ℝ)) := by
    calc
      _ ≤ exp (a*h)*exp (a*h)*exp (-(gateRate a)*h) := by gcongr
      _ ≤ _ := by
        rw [← exp_add,← exp_add,exp_le_exp,gateRate]
        linarith [mul_nonneg ha (Nat.cast_nonneg (α:=ℝ) h)]
  have h3 : panelLoss 6 h (exp (-(gateRate a)*h)) (W*W) ≤ 3*exp (-6*(h:ℝ)) := by
    unfold panelLoss
    linarith
  have h4 := mul_le_mul hm' h3 (by unfold panelLoss; positivity) (exp_pos _).le
  rw [mul_left_comm (exp _),← exp_add] at h4
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  constructor
  · apply h4.trans_lt
    rw [← lt_div_iff₀' (by norm_num : (0:ℝ) < 3),show (h:ℝ) + -6*h = -(5*h:ℝ) by ring,
      exp_neg,one_div,inv_lt_inv₀ (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp (5*(h:ℝ))]
  · have h5 := exp_le_exp.mpr (show (h:ℝ) + -6*h ≤ -↑h by linarith)
    have h6 : exp (-(gateRate a)*h) ≤ exp (-(h:ℝ)) := by
      rw [exp_le_exp,gateRate]
      linarith [mul_nonneg ha (Nat.cast_nonneg (α:=ℝ) h)]
    linarith

end TwoD.D
