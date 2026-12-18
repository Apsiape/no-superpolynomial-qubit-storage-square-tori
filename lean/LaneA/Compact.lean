import Interfaces
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Topology.UniformSpace.Ascoli
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.A
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000


open Real

def family (C : ℝ) : Set (ℝ → ℂ) :=
  {g | (∀ t, ‖g t‖ ≤ C * exp (C * |t|)) ∧ 1/2 ≤ ‖g 0‖ ∧
    ∀ x y, ‖g x - g y‖ ≤ C * exp (C * (|x|+|y|)) * |x-y|}

theorem family_compact (C : ℝ) : IsCompact (family C) := by
  let r (t : ℝ) := C * exp (C * |t|)
  have he : family C = (univ.pi fun t => Metric.closedBall (0:ℂ) (r t)) ∩
      ({g : ℝ → ℂ | 1/2 ≤ ‖g 0‖} ∩ ⋂ x : ℝ, ⋂ y : ℝ,
        {g : ℝ → ℂ | ‖g x - g y‖ ≤ C * exp (C*(|x|+|y|)) * |x-y|}) := by
    ext g
    simp [family,Set.mem_pi,r,Metric.mem_closedBall]
  rw [he]
  apply (isCompact_univ_pi (fun t => isCompact_closedBall (0:ℂ) (r t))).inter_right
  exact (isClosed_le continuous_const (continuous_apply 0).norm).inter (isClosed_iInter fun x =>
    isClosed_iInter fun y => isClosed_le ((continuous_apply x).sub (continuous_apply y)).norm
      continuous_const)

theorem family_equicont {C : ℝ} {ι : Type} {g : ι → ℝ → ℂ} (hg : ∀ i, g i ∈ family C) :
    Equicontinuous g := by
  intro x
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  have hn : Continuous (fun y : ℝ => C * exp (C * (|x|+|y|)) * |x-y|) := by fun_prop
  have he := hn.continuousAt (x := x) |>.eventually (gt_mem_nhds (show
    C * exp (C * (|x|+|x|)) * |x-x| < ε by simpa using hε))
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨δ,hδ,fun y hy i => ?_⟩
  rw [dist_eq_norm]
  exact ((hg i).2.2 x y).trans_lt (hd hy)

def tests (C : ℝ) : Set C(ℝ, ℂ) := {g | ⇑g ∈ family C}

theorem tests_compact (C : ℝ) : IsCompact (tests C) := by
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · have he : ContinuousMap.toFun '' tests C = family C := by
      ext g
      constructor
      · rintro ⟨f,hf,rfl⟩
        exact hf
      · intro hg
        have ht := family_equicont (g := fun _ : Unit => g) (fun _ => hg)
        exact ⟨⟨g,ht.continuous ()⟩,hg,rfl⟩
    rw [he]
    exact family_compact _
  exact family_equicont fun i => i.property

theorem family_of_deriv {C : ℝ} (hC : 0 ≤ C) {g : ℝ → ℂ} (hd : Differentiable ℝ g)
    (hg : ∀ t, ‖g t‖ + ‖deriv g t‖ ≤ C * exp (C * |t|)) (h0 : 1/2 ≤ ‖g 0‖) :
    g ∈ family C := by
  refine ⟨fun t => (le_add_of_nonneg_right (norm_nonneg _)).trans (hg t),h0,fun x y => ?_⟩
  rw [← Real.norm_eq_abs]
  refine Convex.norm_image_sub_le_of_norm_deriv_le
    (s := Icc (-(|x|+|y|)) (|x|+|y|)) (fun z _ => hd z) ?_ (convex_Icc _ _)
    (abs_le.mp (le_add_of_nonneg_left (abs_nonneg x))) (abs_le.mp (le_add_of_nonneg_right (abs_nonneg y)))
  intro t ht
  exact ((le_add_of_nonneg_left (norm_nonneg _)).trans (hg t)).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hC)) hC)

end TwoD.A

