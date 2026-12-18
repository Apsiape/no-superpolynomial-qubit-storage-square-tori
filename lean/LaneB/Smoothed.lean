import LaneB.EchoZ
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

def dressedLoop (A B : Op ι) (P : Op (ι × κ)) (z : ℂ) :=
  (liftR κ (boltz (1/2) A) * liftR κ (echoZ A B z)) * P *
    (liftR κ (echoZ B A z) * liftR κ (boltz (1/2) A)⁻¹)

def smoothRec (A B : Op ι) (P : Op (ι × κ)) := smearAt 0 (fun t => dressedLoop A B P t)

def orbit (A B : Op ι) (C : Op (ι × κ)) (t : ℝ) :=
  liftR κ (echo A B t) * C * liftR κ (echo B A t)

theorem loop_diff (A B : Op ι) (P : Op (ι × κ)) :
    Differentiable ℂ (dressedLoop A B P) := by
  unfold dressedLoop
  exact (((differentiable_const _).mul (lift_diff (echoZ_diff A B))).mul_const _).mul
    ((lift_diff (echoZ_diff B A)).mul_const _)

theorem loop_bound {A B : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian) (P : Op (ι × κ)) :
    stripHalf (dressedLoop A B P) :=
  stripHalf_mul (stripHalf_mul (stripHalf_mul (stripHalf_const _)
    (stripHalf_lift (echoZ_bound ha hb))) (stripHalf_const P))
    (stripHalf_mul (stripHalf_lift (echoZ_bound hb ha)) (stripHalf_const _))

theorem loop_edge {A B : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian) (P : Op (ι × κ)) (t : ℝ) :
    dressedLoop A B P (t+↑((1:ℝ)/2)*Complex.I) =
    orbit A B (liftR κ (boltz (1/2) B) * P * (liftR κ (boltz (1/2) B))⁻¹) t := by
  rw [dressedLoop,← lift_mul,← lift_mul,echoZ_edge,echoZ_edge_inv ha hb,
    lift_mul,lift_mul,lift_inv,orbit]
  simp only [mul_assoc]

theorem smooth_shift {A B : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian) (P : Op (ι × κ)) :
    smoothRec A B P = smearAt (1/2)
      (orbit A B (liftR κ (boltz (1/2) B) * P * (liftR κ (boltz (1/2) B))⁻¹)) := by
  rw [smoothRec,← kernel_shift (loop_diff A B P) (loop_bound ha hb P)
    (by norm_num : |(1:ℝ)/2| ≤ 1/2)]
  simp_rw [loop_edge ha hb]

theorem smooth_recovery {A B Y : Op ι} {W : Op (ι × κ)}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (hy : IsUnit Y) (hw : IsUnit W) :
    smoothRec A B (priorRec (boltz (1/2) B) Y W) =
      smearAt (1/2) (orbit A B (shortRec (boltz (1/2) B) Y W)) := by
  rw [smooth_shift ha hb,short_first (boltz_pd hb _).isUnit hy hw]

theorem loop_integrable {A B : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian) (P : Op (ι × κ)) :
    Integrable (fun t : ℝ => lineK 0 t • dressedLoop A B P t) := by
  obtain ⟨C,_,h⟩ := loop_bound ha hb P
  exact smear_int (by norm_num) ((loop_diff A B P).continuous.comp Complex.continuous_ofReal)
    (fun t => h t (by simp))

end TwoD.B
