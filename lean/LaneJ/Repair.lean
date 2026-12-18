import LaneJ.Partial
import LaneJ.Barriers
import LaneJ.Accumulate

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {L n h k : ℕ} {g : Mesh L n h} {d : Sites (Torus L)} {i : Torus n}
    {f : Frame d n} {b : Bool} {G₀ F E Z Y R : Alg d} {l u e x p q a : ℝ}
    {T : ℕ → Trial d}
open Real
set_option maxHeartbeats 1200000

variable {v : Visible} {j z y : ℕ} {A B : Op (JointSpace j z y)}

theorem repair_window {R : Repair z y} (hp : B.PosSemidef)
    (ha : orderWindow l u A B) (hr : Close e (withEntrance R B) B)
    (hl : 0 ≤ l) (hu : 0 ≤ u) (hx : 0 ≤ x) (hq : 0 ≤ q)
    (h₁ : x*u ≤ l*(1-e)) (h₂ : u*(1+e) ≤ q*l) :
    orderWindow x q (withEntrance R A) A := by
  simp only [orderWindow, Close, psd_iff] at *
  constructor
  · have ht := enter_mono R ha.1
    rw [enter_scale] at ht
    apply (mono_m hx ha.2).trans
    apply le_trans _ ((mono_m hl hr.1).trans ht)
    rw [smul_smul,smul_smul]
    exact scale_m h₁ hp.nonneg
  · have ht := enter_mono R ha.2
    rw [enter_scale] at ht
    apply (ht.trans (mono_m hu hr.2)).trans
    apply le_trans _ (mono_m hq ha.1)
    rw [smul_smul,smul_smul]
    exact scale_m h₂ hp.nonneg

theorem early_out (hp : v.split.PosSemidef) (hv : Insertion g f i b G₀ Z v)
    (ha : Close e v.actual v.split) (hr : Correct v e) (he : 0 ≤ e) (he' : e ≤ 1/8) :
    SingleOutput g f i b G₀ Z (1-6*e) (1+6*e) := by
  obtain ⟨R,hR⟩ := hr
  refine hv.2 R _ _ (by linarith) (by linarith) ?_
  apply repair_window hp (l := 1-e) (u := 1+e) ha hR <;> nlinarith

theorem late_out (hp : v.split.PosSemidef) (hv : Insertion g f i b G₀ Z v)
    (ha : orderWindow (exp (-a)) (exp a) v.actual v.split) (hr : Correct v e)
    (he : e ≤ 1/8) : SingleOutput g f i b G₀ Z 0 (2*exp (2*a)) := by
  obtain ⟨R,hR⟩ := hr
  refine hv.2 R _ _ le_rfl (by positivity) ?_
  apply repair_window hp ha hR (by positivity) (by positivity) le_rfl (by positivity)
  · rw [zero_mul]
    exact mul_nonneg (exp_pos _).le (by linarith)
  · rw [mul_assoc,← exp_add,show 2*a+-a=a by ring,mul_comm (exp a)]
    exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le

end TwoD.J
