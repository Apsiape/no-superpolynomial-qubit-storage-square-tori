import LaneB.Trace
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {I : Type} {ι : Type} [Fintype ι] [DecidableEq ι]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 550000

/-- A sum of single-patch errors controls the distance to the joint range. -/
theorem joint_projection (s : Finset I) (V : I → Submodule ℂ E) (x : E) (δ : I → ℝ)
    (hcomm : ∀ i j y, (V i).starProjection ((V j).starProjection y) =
      (V j).starProjection ((V i).starProjection y))
    (h : ∀ i, ∃ y ∈ V i, ‖x-y‖ ≤ δ i) :
    ∃ y : E, (∀ i ∈ s, y ∈ V i) ∧ ‖x-y‖ ≤ ∑ i ∈ s, δ i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨x,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨y,hy,hd⟩ := ih
    refine ⟨(V i).starProjection y,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact Submodule.starProjection_apply_mem _ _
      rw [← Submodule.starProjection_eq_self_iff,hcomm,
        Submodule.starProjection_eq_self_iff.mpr (hy j hj)]
    obtain ⟨z,hz,he⟩ := h i
    have hz' : ‖x - (V i).starProjection x‖ ≤ δ i := by
      rw [← dist_eq_norm,Submodule.dist_starProjection_eq_infDist]
      exact (Metric.infDist_le_dist_of_mem (show z ∈ (V i : Set E) from hz)).trans
        (by rwa [dist_eq_norm])
    rw [Finset.sum_insert hi]
    apply (norm_sub_le_norm_sub_add_norm_sub x ((V i).starProjection x) _).trans
    refine add_le_add hz' ?_
    rw [← map_sub]
    exact ((V i).norm_starProjection_apply_le _).trans hd

theorem unit_intersection (s : Finset I) (V : I → Submodule ℂ E) {x : E} (hx : ‖x‖ = 1)
    (δ : I → ℝ) (hδ : ∑ i ∈ s, δ i < 1)
    (hcomm : ∀ i j y, (V i).starProjection ((V j).starProjection y) =
      (V j).starProjection ((V i).starProjection y))
    (h : ∀ i, ∃ y ∈ V i, ‖x-y‖ ≤ δ i) :
    ∃ y : E, ‖y‖ = 1 ∧ (∀ i ∈ s, y ∈ V i) ∧ ‖x-y‖ ≤ 2 * ∑ i ∈ s, δ i := by
  obtain ⟨y,hy,hd⟩ := joint_projection s V x δ hcomm h
  have hp : 0 < ‖y‖ := by linarith [norm_sub_norm_le x y]
  let z := (‖y‖ : ℂ)⁻¹ • y
  have hz : ‖z‖ = 1 := by
    unfold z
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos hp,inv_mul_cancel₀ hp.ne']
  refine ⟨z,hz,fun i hi => (V i).smul_mem _ (hy i hi),?_⟩
  have he : y - z = ((‖y‖ : ℂ) - 1) • z := by
    rw [sub_smul,one_smul,show (‖y‖ : ℂ) • z = y from
      smul_inv_smul₀ (by exact_mod_cast hp.ne') _]
  have he' : ‖y-z‖ ≤ ‖x-y‖ := by
    rw [he,norm_smul,hz,mul_one,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,← hx,norm_sub_rev x y]
    exact abs_norm_sub_norm_le _ _
  linarith [norm_sub_le_norm_sub_add_norm_sub x y z]

theorem density_distance {X Y : Op ι} (hx : hs X = 1) (hy : hs Y = 1)
    (hd : (X*Xᴴ - Y*Yᴴ).IsHermitian) :
    B.hermTraceNorm hd ≤ 2 * hs (X-Y) := by
  obtain ⟨T,ht,he⟩ := B.hermTrace_witness hd
  have hu (A C : Op ι) : ‖trace (Aᴴ * (T*C))‖ ≤ hs A * hs C := by
    refine (trace_cs A (T*C)).trans (mul_le_mul_of_nonneg_left ?_ (hs_nn _))
    exact (hs_left T C).trans (mul_le_of_le_one_left (hs_nn _) ht.2)
  have hf : X * Xᴴ - Y * Yᴴ = X * (X-Y)ᴴ + (X-Y) * Yᴴ := by
    rw [conjTranspose_sub]
    noncomm_ring
  rw [← he,mass,hf,add_mul,trace_add,Complex.add_re,mul_assoc,mul_assoc,
    trace_mul_comm X,trace_mul_comm (X-Y),mul_assoc,mul_assoc]
  have h1 := (Complex.abs_re_le_norm _).trans (hu (X-Y) X)
  have h2 := (Complex.abs_re_le_norm _).trans (hu Y (X-Y))
  rw [hx,mul_one] at h1
  rw [hy,one_mul] at h2
  linarith [(abs_le.mp h1).2,(abs_le.mp h2).2]

end TwoD.D
