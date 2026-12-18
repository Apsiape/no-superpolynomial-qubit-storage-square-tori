import LaneD.PathControl
import LaneB.Partition
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {K X Y : Op ι} {Q : Op (ι × κ)} {z : ℂ} {p q M N : ℝ}

theorem boltz_pair (K : Op ι) (s : ℝ) : boltz s K * boltz (-s) K = 1 := by
  rw [← boltz_add,add_neg_cancel,boltz,neg_zero,zero_smul,NormedSpace.exp_zero]

theorem boltz_pair' (K : Op ι) (s : ℝ) : boltz (-s) K * boltz s K = 1 :=
  mul_eq_one_comm.mp (boltz_pair K s)

theorem ex_path (K V : Op ι) (s t : ℝ) :
    HasDerivAt (fun x : ℝ => boltz (-s) (K+x • V))
      (duhamel (s • (K+t • V)) (s • V)) t := by
  have e (x : ℝ) : s • (K+x • V) = s • K + x • (s • V) := by rw [smul_add,smul_comm x]
  simp only [boltz,neg_neg,e]
  exact exp_deriv _ _ _

theorem tangent_eq (K V : Op ι) (s x : ℝ) :
    bridge (s • K) (s • K) (s • V) x * boltz s K = s • kick K ((1-x)*s) V := by
  have he (t : ℝ) : NormedSpace.exp (t • (s • K)) = boltz (-(t*s)) K := by
    rw [smul_smul,boltz,neg_neg]
  rw [bridge,he,he,mul_assoc,← boltz_add,show -(x*s) + s = (1-x)*s by ring,
    kick,mul_smul_comm,smul_mul_assoc]

theorem tangent_bound {V : Op ι} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ u ∈ Icc 0 s, ‖kick K u V‖ ≤ M) :
    ‖duhamel (s • K) (s • V) * boltz s K‖ ≤ s*M := by
  let L := rightM (boltz s K)
  change ‖L (duhamel _ _)‖ ≤ _
  rw [duhamel,← L.intervalIntegral_comp_comm ((bridge_cont _ _ _).intervalIntegrable _ _)]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := s*M) ?_).trans
  · simp
  intro x hx
  rw [uIoc_of_le zero_le_one] at hx
  change ‖bridge _ _ _ x * boltz s K‖ ≤ _
  rw [tangent_eq,norm_smul,Real.norm_of_nonneg hs]
  exact mul_le_mul_of_nonneg_left (h _ ⟨mul_nonneg (sub_nonneg.mpr hx.2) hs,
    mul_le_of_le_one_left hs (by linarith [hx.1])⟩) hs

def tangent (K V : Op ι) (s : ℝ) := duhamel (s • K) (s • V) * boltz s K

theorem frame_pos_deriv (K V : Op ι) (s t : ℝ) :
    HasDerivAt (fun x : ℝ => boltz (-s) (K+x • V))
      (tangent (K+t • V) V s * boltz (-s) (K+t • V)) t := by
  rw [tangent,mul_assoc,boltz_pair,mul_one]; exact ex_path K V s t

theorem frame_neg_deriv (K V : Op ι) (s t : ℝ) :
    HasDerivAt (fun x : ℝ => boltz s (K+x • V))
      (boltz s (K+t • V) * -tangent (K+t • V) V s) t := by
  have hm := ex_path K V (-s) t
  rw [neg_neg] at hm
  have hp := frame_pos_deriv K V s t
  have h := hm.mul hp
  simp only [Pi.mul_def,boltz_pair] at h
  have h' := h.unique (hasDerivAt_const t (1:Op ι))
  rw [← mul_assoc,← add_mul] at h'
  have h'' := congrArg (· * boltz s (K+t • V)) h'
  rw [mul_assoc,boltz_pair',mul_one,zero_mul] at h''
  rw [mul_neg,← eq_neg_iff_add_eq_zero.mpr h'']
  exact hm

theorem gronwall_unit [Nonempty ι] {f g : ℝ → Op ι} (hz : f 0 = 1)
    (hd : ∀ x, HasDerivAt f (g x) x) (hc : 0 ≤ M)
    (h : ∀ x ∈ Icc (0:ℝ) 1, ‖g x‖ ≤ M*‖f x‖) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖f t‖ ≤ Real.exp M := by
  have he := norm_le_gronwallBound_of_norm_deriv_right_le (a := 0) (b := 1)
    (K := M) (ε := 0) (δ := 1)
    (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).continuousOn
    (fun x _ => (hd x).hasDerivWithinAt) (by rw [hz,norm_one])
    (fun x hx => by rw [add_zero];exact h x ⟨hx.1,hx.2.le⟩) t ht
  simp only [gronwallBound_ε0,one_mul,sub_zero] at he
  exact he.trans (Real.exp_le_exp.mpr (mul_le_of_le_one_right hc ht.2))

end TwoD.D
