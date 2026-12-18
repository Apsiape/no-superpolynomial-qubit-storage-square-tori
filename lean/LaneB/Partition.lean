import LaneB.Duhamel
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open NormedSpace

theorem trace_test {A X : Op ι} (ha : 0 ≤ A) (hx : X.IsHermitian) :
    |mass (X*A)| ≤ ‖X‖ * mass A := by
  have h1 := IsSelfAdjoint.le_algebraMap_norm_self X hx
  have h2 := IsSelfAdjoint.neg_algebraMap_norm_le_self X hx
  rw [Algebra.algebraMap_eq_smul_one] at h1 h2
  have he := mass_mul_mono h1 ha
  have hf := mass_mul_mono h2 ha
  rw [neg_mul, smul_mul_assoc, one_mul, show ∀ Y : Op ι, mass (-Y) = -mass Y by
    intro Y; simp [mass], mass_smul] at hf
  rw [smul_mul_assoc, one_mul, mass_smul] at he
  exact abs_le.mpr ⟨hf,he⟩

theorem exp_pos_herm {A : Op ι} (h : A.IsHermitian) : (exp A).PosDef := by
  simpa [boltz] using boltz_pd h (-1)

theorem log_trace_deriv [Nonempty ι] {A B : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.log (mass (exp (A+t • B))))
      (mass (B * exp (A+x • B)) / mass (exp (A+x • B))) x ∧
    ‖mass (B * exp (A+x • B)) / mass (exp (A+x • B))‖ ≤ ‖B‖ := by
  have he := exp_pos_herm (ha.add (hb.smul (show IsSelfAdjoint x by simp [IsSelfAdjoint])))
  have hp : 0 < mass (exp (A+x • B)) := (Complex.pos_iff.mp he.trace_pos).1
  have hd : HasDerivAt (fun t : ℝ => mass (exp (A+t • B))) (mass (B * exp (A+x • B))) x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (trace_exp_deriv _ _ _)
  refine ⟨hd.log hp.ne', ?_⟩
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  exact trace_test he.posSemidef.nonneg hb

theorem partition_log [Nonempty ι] {K D : Op ι} (hk : K.IsHermitian) (hd : D.IsHermitian) :
    |Real.log (partition 1 K) - Real.log (partition 1 D)| ≤ ‖K-D‖ := by
  have he := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun x _ => (log_trace_deriv hd.neg (hd.sub hk) x).1.hasDerivWithinAt)
    (fun x _ => (log_trace_deriv hd.neg (hd.sub hk) x).2)
  rw [norm_sub_rev K D]
  simpa [Real.norm_eq_abs, partition,boltz,mass,show -D + (D-K) = -K by abel] using he

theorem partition_ratio [Nonempty ι] {K D : Op ι} (hk : K.IsHermitian) (hd : D.IsHermitian)
    {v : ℝ} (hv : ‖K-D‖ ≤ v) :
    Real.sqrt (partition 1 K) / Real.sqrt (partition 1 D) ≤ Real.exp v := by
  have hp := partition_pos hk 1
  have hq := partition_pos hd 1
  have he := (abs_le.mp (partition_log hk hd)).2.trans hv
  have hv' := (norm_nonneg _).trans hv
  rw [← Real.sqrt_div hp.le]
  apply Real.sqrt_le_iff.mpr
  refine ⟨(Real.exp_pos _).le,?_⟩
  rw [← Real.exp_log (div_pos hp hq),Real.log_div hp.ne' hq.ne',
    pow_two,← Real.exp_add,Real.exp_le_exp]
  linarith

def ratioFlow (K D : Op ι) (t : ℝ) := boltz (-t) K * boltz t D

theorem ratioFlow_deriv (K D : Op ι) (x : ℝ) :
    HasDerivAt (ratioFlow K D) (kick K x (K-D) * ratioFlow K D x) x := by
  have he : boltz x K * boltz (-x) K = 1 := by
    rw [← boltz_add,add_neg_cancel]; simp [boltz, exp_zero]
  have hl : HasDerivAt (fun s : ℝ => boltz (-s) K) (boltz (-x) K * K) x := by
    simpa only [boltz,neg_neg] using hasDerivAt_exp_smul_const K x
  have hr : HasDerivAt (fun s : ℝ => boltz s D) (-(D * boltz x D)) x := by
    simpa [Function.comp_def,boltz] using
      (hasDerivAt_exp_smul_const' D (-x)).scomp x (hasDerivAt_id' x).neg
  convert! hl.mul hr using 1
  rw [kick,ratioFlow,mul_assoc,← mul_assoc (boltz x K),he,one_mul,mul_sub,sub_mul,
    mul_neg,sub_eq_add_neg,mul_assoc _ D]

theorem ratioFlow_bound [Nonempty ι] {K D : Op ι} {s v : ℝ} (hs : 0 ≤ s)
    (h : ∀ t ∈ Set.Icc 0 s, ‖kick K t (K-D)‖ ≤ v) :
    ‖ratioFlow K D s‖ ≤ Real.exp (v*s) := by
  have hc : Continuous (ratioFlow K D) :=
    continuous_iff_continuousAt.mpr fun _ => (ratioFlow_deriv _ _ _).continuousAt
  have hz : ‖ratioFlow K D 0‖ ≤ 1 := by simp [ratioFlow,boltz,exp_zero]
  have he := norm_le_gronwallBound_of_norm_deriv_right_le (a := 0) (b := s)
    (K := v) (ε := 0) hc.continuousOn
    (fun x _ => (ratioFlow_deriv K D x).hasDerivWithinAt) hz
    (fun x hx => by
      rw [add_zero]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (h x ⟨hx.1,hx.2.le⟩) (norm_nonneg _)))
    s ⟨hs,le_rfl⟩
  simpa only [gronwallBound_ε0,one_mul,sub_zero] using he

end TwoD.B
