import LaneB.RootLift
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

variable {σ τ υ ρ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    [Fintype υ] [DecidableEq υ] [Fintype ρ] [DecidableEq ρ]

theorem tr_pd [Nonempty κ] {A : Op (ι × κ)} (ha : A.PosDef) : (trOut A).PosDef := by
  let f := fun k : κ => fun i : ι => (i,k)
  have h (k : κ) : Function.Injective (f k) := fun _ _ h => congrArg Prod.fst h
  have he : trOut A = ∑ k, A.submatrix (f k) (f k) := by ext; simp [trOut,f,Matrix.sum_apply]
  rw [he]
  exact Matrix.posDef_sum Finset.univ_nonempty (fun k _ => ha.submatrix (h k))

theorem pair_pd (κ : Type) [Fintype κ] [DecidableEq κ] {X : Op ι} (hx : X.PosDef) :
    (liftR κ X).PosDef :=
  (show (liftR κ X).PosSemidef from hx.posSemidef.kronecker PosSemidef.one).posDef_iff_isUnit.mpr
    (lift_unit hx.isUnit)

theorem sqrt_pd_of_pd {X : Op ι} (hx : X.PosDef) : (CFC.sqrt X).PosDef :=
  (CFC.sqrt_nonneg X).posSemidef.posDef_iff_isUnit.mpr
    ((CFC.isUnit_sqrt_iff X hx.posSemidef.nonneg).mpr hx.isUnit)

theorem square_pd {X : Op ι} (hx : X.PosDef) : (X*Xᴴ).PosDef :=
  (posSemidef_self_mul_conjTranspose X).posDef_iff_isUnit.mpr
    (hx.isUnit.mul hx.conjTranspose.isUnit)

def traceRoot (W : Op (ι × κ)) := CFC.sqrt (trOut (W*Wᴴ))

theorem trace_root_pd [Nonempty κ] {W : Op (ι × κ)} (hw : W.PosDef) :
    (traceRoot W).PosDef := sqrt_pd_of_pd (tr_pd (square_pd hw))

theorem trace_root_eq (W : Op (ι × κ)) : trOut (W*Wᴴ) = traceRoot W*(traceRoot W)ᴴ :=
  (sqrt_gram _ (trOut_pos (posSemidef_self_mul_conjTranspose W).nonneg)).symm

theorem trace_root_comm {P : Op (τ × ι)} {W : Op (ι × κ)} (hw : W.PosDef)
    (hp : Commute (surround τ W) (liftR κ P)) :
    Commute (external τ (traceRoot W)) P := by
  have h : Commute (liftR κ P) (surround τ (W*Wᴴ)) := by
    rw [hw.isHermitian.eq,surround_mul]
    exact hp.symm.mul_right hp.symm
  have ht := trace_commute h
  rw [surround_out] at ht
  rw [traceRoot,← root_external _ (trOut_pos (posSemidef_self_mul_conjTranspose W).nonneg)]
  exact ht.symm.cfcₙ_nnreal NNReal.sqrt


end TwoD.B
