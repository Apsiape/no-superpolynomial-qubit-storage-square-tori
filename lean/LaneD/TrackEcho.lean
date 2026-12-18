import LaneD.Walls
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {K X Y : Op ι} {Q : Op (ι × κ)} {z : ℂ} {p q M N : ℝ}

open Real
variable [Nonempty ι] {H V : Op ι} {s t r E : ℝ}

theorem scalar_pulse_bound {H V : Op ι} {C v : ℝ} (P : Op ι →L[ℂ] ℂ) (hc : 0 ≤ C)
    (h : ∀ t : ℝ, ‖P (evolve H V t)‖ ≤ C * Real.exp (v*|t|)) (t : ℝ) :
    ‖P (pulse H V t)‖ ≤ C * Real.exp ((|v|+1)*|t|) := by
  have hE : Continuous (evolve H V) :=
    continuous_iff_continuousAt.mpr fun u => (evolve_deriv H V u).continuousAt
  have hg : Continuous (fun u => Complex.I • evolve H V u) := (continuous_const (y := Complex.I)).smul hE
  rw [pulse,← P.intervalIntegral_comp_comm (hg.intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := C * Real.exp (|v| *|t|)) ?_).trans ?_
  · intro u hu
    rw [map_smul,norm_smul,Complex.norm_I,one_mul]
    apply (h u).trans
    have hout : |u| ≤ |t| := by
      replace hu := Set.uIoc_subset_uIcc hu
      rw [Set.mem_uIcc] at hu
      rw [abs_le]
      rcases hu with hu|hu <;> constructor <;> linarith [hu.1,hu.2,le_abs_self t,neg_le_abs t]
    gcongr
    exact le_abs_self _
  · rw [sub_zero,add_mul,one_mul,Real.exp_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp |t|]) (by positivity)

theorem scalar_cut_bound {H V : Op ι} (hh : H.IsHermitian) {y : ℝ} (hy : |y| ≤ 1/2)
    {C v : ℝ} (P : Op ι →L[ℂ] ℂ) (hc : 0 ≤ C)
    (h : ∀ t : ℝ, ‖P (evolve H V t)‖ ≤ C * Real.exp (v*|t|)) :
    ‖P (cutIntegral y H V)‖ ≤ C * kernelCost y v := by
  rw [cutIntegral,← P.integral_comp_comm (pulse_integrable hh V hy),
    kernelCost,← integral_const_mul]
  refine norm_integral_le_of_norm_le ((cutKernel_moment hy (|v|+1)).const_mul C) ?_
  filter_upwards with t
  rw [map_smul,norm_smul,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (scalar_pulse_bound P hc h t) (norm_nonneg _)


theorem track_cut_gen (hk : K.IsHermitian) (hE : 0 ≤ E)
    (h : ∀ u, Tracked z H Q (evolve K V u) (E*exp (r*|u|))) :
    Tracked z H Q (adCalc K cutA V) (E*kernelCost 0 r) := by
  rw [generator_A hk]
  intro f hf
  exact scalar_cut_bound hk (by norm_num) (reading z H Q f) hE (fun u => h u f hf)

theorem transport (H K V : Op ι) (t : ℝ) :
    evolve K V t = echo K H (-t) * evolve H V t * echo H K (-t) := by
  simp only [evolve,echo,neg_neg,mul_assoc,← mul_assoc (B.wave H (-t)) (B.wave H t),
    mul_eq_one_comm.mp (wave_cancel H t),one_mul]

def StageError (H K V : Op ι) (z : ℂ) (Q : Op (ι × κ)) (r E : ℝ) : Prop :=
  (∀ u, Tracked z H Q (evolve H V u) (E*exp (r*|u|))) ∧
  ∀ t ∈ Icc (0:ℝ) 1, ∀ u, Tracked z H Q (evolve H (K+t • V-H) u) (E*exp (r*|u|))

theorem move_cost (hh : H.IsHermitian) (hz : z.re = s) (X : Op ι) :
    ‖move H z X‖ = ‖kick H s X‖ := by rw [move_norm hh,hz,move_real]

theorem track_echo (h : Corridor H K V s M) (hz : z.re = s) (hr : 0 ≤ r) (he : 0 ≤ E)
    (ha : StageError H K V z Q r E) (ht : t ∈ Icc (0:ℝ) 1) (u : ℝ) :
    Tracked z H Q (echo H (K+t • V) u) (wall s M * (E*exp ((r+1)*|u|))) := by
  have hk := segment_herm h.base h.term t
  refine track_mono (track_path (fun x => echo_unitary h.full hk x)
    (by simp [echo,wave_zero]) (echo_deriv H (K+t • V)) u
    (wall_pos s M) (K := H) (z := z) (Q := Q)
    (fun x _ => (move_cost h.full hz _).le.trans (wall_echo h ht x).1)
    (M := E*exp (r*|u|)) ?_) ?_
  · intro x hx
    have h1 := track_scale (ha.2 t ht (-x)) Complex.I
    rw [Complex.norm_I,one_mul,abs_neg] at h1
    exact track_mono h1 (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_uIcc hx) hr)) he)
  · rw [add_mul,one_mul,Real.exp_add]
    simp only [← mul_assoc]
    apply mul_le_mul_of_nonneg_left
    · linarith [Real.add_one_le_exp |u|]
    · have := wall_pos s M; positivity

theorem track_echo_back (h : Corridor H K V s M) (hz : z.re = s) (hr : 0 ≤ r) (he : 0 ≤ E)
    (ha : StageError H K V z Q r E) (ht : t ∈ Icc (0:ℝ) 1) (u : ℝ) :
    Tracked z H Q (echo (K+t • V) H u) (wall s M * (wall s M * (E*exp ((r+1)*|u|)))) := by
  apply track_reverse (wall_pos s M)
    (unitary_bound (echo_unitary (segment_herm h.base h.term t) h.full u))
    ((move_cost h.full hz _).le.trans (wall_echo h ht u).2) _ (track_echo h hz hr he ha ht u)
  rw [echo_trans,echo,mul_eq_one_comm.mp (wave_cancel H u)]

end TwoD.D
