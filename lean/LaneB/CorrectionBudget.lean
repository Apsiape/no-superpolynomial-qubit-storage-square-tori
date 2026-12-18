import LaneB.ModSize
import LaneB.ExpOps
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
set_option linter.unusedSectionVars false
open TwoD.J

def recoverySpeed (H : ℝ) := gaugeSpeed H (outerRate H)

def recoveryGram (H c : ℝ) (k : ℕ) :=
  gramTol c (radialShort H k * radialTime H k) 1 (radialTime H k)

def recoveryBand (H c : ℝ) (k : ℕ) :=
  bandTol c (radialShort H k * radialTime H k) (Real.exp (2*radialLong H))
    (2*radialLong H) 1 (radialTime H k)

def recoveryCharge (H c : ℝ) (k : ℕ) :=
  (2+recoveryGram H c k)*recoveryGram H c k +
    radialCharge H (outerRate H)*Real.exp (-(k:ℝ))

def recoveryPrice (H c : ℝ) (k : ℕ) :=
  3*(relativeCost (4*Real.exp (2*radialLong H)) 1 (2*radialLong H) (recoverySpeed H)*
    (2*recoveryCharge H c k))

structure RecoveryBudget (H c δ : ℝ) (h k : ℕ) : Prop where
  size : 0 < h
  width : k ≤ h
  large : 10000*(⌈H⌉₊+1) ≤ k
  load : 8*radialLoad H ≤ k
  time : 1 ≤ radialTime H k
  pos : 0 < c
  disk : 2*diskCost*c ≤ 1
  short : radialShort H k ≤ c
  long : 2*radialLong H ≤ c * Real.exp (radialTime H k)
  small : radialShort H k * radialTime H k ≤ 1
  budget : recoveryBand H c k < 1
  speed : modEnvelope H (recoverySpeed H) * (h:ℝ)^2 ≤ 2^(k^3)
  split : (splitCost (k^3) (recoverySpeed H))^2 * recoveryCharge H c k ≤ 1/32
  error : recoveryPrice H c k ≤ 1
  total : let x := recoveryPrice H c k
          let y := 3*recoveryBand H c k
          x+y+x*y ≤ δ

theorem radial_small (H : ℝ) : ExpSmall (radialShort H) := by
  have h := ((small_expRate (by norm_num : (0:ℝ) < 1/2)).scale (radialLoad H)).scale (Real.exp 1)
  have he : ∀ k : ℕ, radialShort H k =
      Real.exp 1 * (radialLoad H * Real.exp (-(1/2)*k)) := by
    intro k
    rw [radialShort,shortCost,show -((k:ℝ)/2) = -(1/2)*k by ring]
    rfl
  simpa only [funext he] using h

theorem recovery_time (H : ℝ) (k : ℕ) : radialTime H k = (radialDelay H)⁻¹*k := by
  rw [radialTime,div_eq_inv_mul]

theorem eventual_budget (H : ℝ) :
    ∃ q : ℝ, 0 < q ∧ ∀ᶠ h : ℕ in atTop, ∃ c : ℝ,
      RecoveryBudget H c (correctionErr 1 q (junctionWidth h)) h (junctionWidth h) := by
  have hu := inv_pos.mpr (delay_pos H)
  have ht := time_small hu (recovery_time H)
  have hs := radial_small H
  have he : ExpSmall (fun k => radialShort H k * radialTime H k) := by
    simpa only [recovery_time,mul_left_comm,mul_assoc,mul_comm] using
      hs.times_linear.scale (radialDelay H)⁻¹
  obtain ⟨c,hc,hp,hm⟩ := small_window hs hu (radialLong H) (recovery_time H)
  have hg : ExpSmall (fun k => recoveryGram H (c k) k) := column_small hc he ht
  have hb : ExpSmall (fun k => recoveryBand H (c k) k) := register_small hc he ht (radialLong H)
  have hf : ExpSmall (fun k => Real.exp (-(k:ℝ))) := by
    simpa only [neg_mul,one_mul] using small_expRate zero_lt_one
  have hj : ExpSmall (fun k => recoveryCharge H (c k) k) :=
    (hg.add_const_mul 2 hg).add (hf.scale (radialCharge H (outerRate H)))
  have hx : ExpSmall (fun k => recoveryPrice H (c k) k) :=
    ((hj.scale 2).scale (relativeCost (4*Real.exp (2*radialLong H)) 1
      (2*radialLong H) (recoverySpeed H))).scale 3
  have hy := hb.scale 3
  obtain ⟨q,hq,htot⟩ := ((hx.add hy).add (hx.mul hy)).bound
  refine ⟨q,hq,?_⟩
  have hlim := width_diverges
  filter_upwards [eventually_gt_atTop (0:ℕ),width_upper,
    hlim.eventually (eventually_ge_atTop (10000*(⌈H⌉₊+1))),
    hlim.eventually (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (8*radialLoad H))),
    hlim.eventually hm,hlim.eventually (he.below zero_lt_one),
    hlim.eventually (hb.below zero_lt_one),cubic_dominates (modEnvelope H (recoverySpeed H)),
    hlim.eventually ((hj.split (recoverySpeed H)).below (by norm_num : (0:ℝ) < 1/32)),
    hlim.eventually (hx.below zero_lt_one),hlim.eventually htot]
      with h h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁
  rw [correctionErr,one_mul]
  exact ⟨c (junctionWidth h),h₁,h₂,h₃,h₄,h₅.2.1,hp _,h₅.1,h₅.2.2.1,h₅.2.2.2,
    h₆.le,h₇,h₈,h₉.le,h₁₀.le,h₁₁⟩

end TwoD.B

