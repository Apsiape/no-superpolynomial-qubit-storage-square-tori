import LaneD.Nonvacuity
import LaneA.Letter
import Mathlib.MeasureTheory.Measure.Haar.Basic

noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Classical
namespace TwoD.D

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Op ι}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 360000

theorem rot_apply (H X : Op ι) (t : ℝ) : rotation H t X = A.move H (Complex.I*t) X := rfl

theorem rot_zero (H : Op ι) : rotation H 0 = 1 := by
  ext1 X
  exact idRotation_apply H X

theorem rot_add (H : Op ι) (t u : ℝ) :
    rotation H (t+u) = rotation H t * rotation H u := by
  ext1 X
  change A.move H (Complex.I * ((t+u : ℝ) : ℂ)) X =
    A.move H (Complex.I*t) (A.move H (Complex.I*u) X)
  rw [Complex.ofReal_add,mul_add,A.move_add]

def transposeMap : SuperC ι →L[ℂ] SuperC ι := LinearMap.toContinuousLinearMap
  { toFun := fun T => LinearMap.toContinuousLinearMap
      { toFun := fun X => Matrix.of fun i j => trace (X * T (single j i 1))
        map_add' := by intros; ext; simp only [of_apply,add_mul,trace_add,Matrix.add_apply]
        map_smul' := by intros; ext; simp only [of_apply,smul_mul_assoc,trace_smul,Matrix.smul_apply,
          RingHom.id_apply] }
    map_add' := by
      intro T U
      ext X i j
      change trace (X * (T _ + U _)) = trace (X * T _) + trace (X * U _)
      rw [mul_add,trace_add]
    map_smul' := by
      intro c T
      ext X i j
      change trace (X * (c • T _)) = c • trace (X * T _)
      rw [mul_smul_comm,trace_smul] }

theorem transpose_rot (H : Op ι) (t : ℝ) : transposeMap (rotation H t) = rotation H (-t) := by
  ext X i j
  change trace (X * rotation H t (single j i 1)) = rotation H (-t) X i j
  have key (Z : Op ι) : trace (Z * single j i 1) = Z i j := by simp [trace_mul_single]
  rw [← key (rotation H (-t) X),rot_apply,rot_apply,Complex.ofReal_neg,mul_neg,A.move,A.move,neg_neg]
  simp only [← mul_assoc]
  rw [trace_mul_cycle, ← mul_assoc]

theorem closed_mul {E : Type} [TopologicalSpace E] [Mul E] [ContinuousMul E]
    (f : ℝ → E) (hf : ∀ t u, f (t+u) = f t * f u)
    {x y : E} (hx : x ∈ closure (range f)) (hy : y ∈ closure (range f)) :
    x * y ∈ closure (range f) := by
  have left (t : ℝ) : f t * y ∈ closure (range f) := by
    refine closure_minimal (s := range f) (t := (fun q => f t * q) ⁻¹' closure (range f)) ?_
      (isClosed_closure.preimage (continuous_const.mul continuous_id)) hy
    rintro _ ⟨u,rfl⟩
    exact subset_closure ⟨t+u,hf t u⟩
  refine closure_minimal (s := range f) (t := (fun q => q * y) ⁻¹' closure (range f)) ?_
    (isClosed_closure.preimage (continuous_id.mul continuous_const)) hx
  rintro _ ⟨t,rfl⟩
  exact left t

theorem rot_closed_mul (U V : Rotations H) : rotMap U * rotMap V ∈ closure (range (rotation H)) :=
  closed_mul (rotation H) (rot_add H) U.property V.property

theorem rot_closed_inv (U : Rotations H) : transposeMap (rotMap U) ∈ closure (range (rotation H)) := by
  refine closure_minimal (s := range (rotation H))
    (t := transposeMap ⁻¹' closure (range (rotation H))) ?_
    (isClosed_closure.preimage transposeMap.continuous) U.property
  rintro _ ⟨t,rfl⟩
  exact subset_closure ⟨-t,(transpose_rot H t).symm⟩

theorem rot_left_inv (U : Rotations H) : transposeMap (rotMap U) * rotMap U = 1 := by
  refine closure_minimal (s := range (rotation H))
    (t := {Q | transposeMap Q * Q = 1}) ?_
    (isClosed_eq (transposeMap.continuous.mul continuous_id) continuous_const) U.property
  rintro _ ⟨t,rfl⟩
  change transposeMap (rotation H t) * rotation H t = 1
  rw [transpose_rot,← rot_add,neg_add_cancel,rot_zero]

@[instance_reducible]
def rotationsGroup (H : Op ι) : Group (Rotations H) where
  mul U V := ⟨rotMap U * rotMap V,rot_closed_mul U V⟩
  one := idRotation H
  inv U := ⟨transposeMap (rotMap U),rot_closed_inv U⟩
  mul_assoc U V W := Subtype.ext (mul_assoc (rotMap U) (rotMap V) (rotMap W))
  one_mul U := Subtype.ext (show rotation H 0 * rotMap U = rotMap U by rw [rot_zero,one_mul])
  mul_one U := Subtype.ext (show rotMap U * rotation H 0 = rotMap U by rw [rot_zero,mul_one])
  inv_mul_cancel U := Subtype.ext ((rot_left_inv U).trans (rot_zero H).symm)

theorem rot_cont (H : Op ι) : Continuous (rotMap (H := H)) := continuous_subtype_val

theorem rotations_compact [Nonempty ι] (h : H.IsHermitian) : CompactSpace (Rotations H) := by
  let : ProperSpace (SuperC ι) := FiniteDimensional.proper ℂ (SuperC ι)
  have hb : range (rotation H) ⊆ Metric.closedBall (0 : SuperC ι) 1 := by
    rintro _ ⟨t,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro X
    rw [rot_apply,← A.turn_eq h,A.turn_norm h,one_mul]
  have hc := (isCompact_closedBall (0 : SuperC ι) 1).of_isClosed_subset isClosed_closure
    (closure_minimal hb Metric.isClosed_closedBall)
  exact isCompact_iff_compactSpace.mp hc

theorem haar_exists [Nonempty ι] (h : H.IsHermitian) : ∃ μ, HaarLaw H μ := by
  let := rotationsGroup H
  let : IsTopologicalGroup (Rotations H) := {
    continuous_mul := ((rot_cont H).comp continuous_fst |>.mul
      ((rot_cont H).comp continuous_snd)).subtype_mk _
    continuous_inv := (transposeMap.continuous.comp (rot_cont H)).subtype_mk _ }
  let := rotations_compact h
  let K : TopologicalSpace.PositiveCompacts (Rotations H) :=
    ⟨⟨univ,isCompact_univ⟩, by rw [interior_univ]; exact univ_nonempty⟩
  let μ := Measure.haarMeasure K
  exact ⟨μ,⟨Measure.haarMeasure_self⟩,fun V =>
    ⟨(V * ·),fun U => rfl, (continuous_const.mul continuous_id).measurable,
      map_mul_left_eq_self μ V⟩⟩

end TwoD.D
