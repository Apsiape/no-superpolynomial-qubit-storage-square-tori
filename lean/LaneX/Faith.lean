import LaneX.Bounds
import LaneB.Register

noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.X
open TwoD.B
open TwoD.J (Mesh Slots doubled drawn route layers original)

set_option linter.unusedSectionVars false

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {F : Interaction e}
variable {d₀ z m : ℕ} {r J β C c A B H Q q : ℝ} {t : PerRates}

set_option maxHeartbeats 480000


open Real
set_option maxHeartbeats 470000
variable {X Y : Op ι} {U V : Op (ι × κ)}

theorem scalar_inv {t : ℝ} (ht : 0 < t) (ι : Type) [Fintype ι] [DecidableEq ι] :
    (t • (1 : Op ι))⁻¹ = t⁻¹ • (1 : Op ι) := by
  apply Matrix.inv_eq_left_inv
  rw [smul_mul_assoc,one_mul,inv_smul_smul₀ ht.ne']

theorem scalar_strict {t : ℝ} (ht : 0 < t) (ι : Type) [Fintype ι] [DecidableEq ι] :
    IsStrictlyPositive (t • (1 : Op ι)) := by
  refine ⟨smul_nonneg ht.le zero_le_one,IsUnit.of_mul_eq_one (t⁻¹ • (1 : Op ι)) ?_⟩
  rw [smul_mul_assoc,one_mul,smul_inv_smul₀ ht.ne']

theorem scalar_norm {b : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ X) (he : X ≤ b • (1 : Op ι)) :
    ‖X‖ ≤ b := by
  apply (CStarAlgebra.norm_le_iff_le_algebraMap X hb hx).mpr
  rwa [Algebra.algebraMap_eq_smul_one]

theorem window_strict {t : ℝ} (ht : 0 < t) (hx : Window C X (t • (1 : Op ι))) : X.PosDef := by
  have h := hx.1
  rw [smul_smul] at h
  exact Matrix.isStrictlyPositive_iff_posDef.mp ((scalar_strict (mul_pos (exp_pos _) ht) _).of_le h)

theorem window_pd (hx : Window C X 1) : X.PosDef := by
  apply window_strict (C := C) zero_lt_one
  rwa [one_smul]

theorem product_pd (hx : X.PosDef) (hy : Y.PosDef) (hc : Commute X Y) : (X*Y).PosDef :=
  (hc.mul_nonneg hx.posSemidef.nonneg hy.posSemidef.nonneg).posSemidef.posDef_iff_isUnit.mpr
    (hx.isUnit.mul hy.isUnit)

theorem scalar_condition {t : ℝ} (ht : 0 < t) (hx : Window C X (t • (1 : Op ι))) :
    ‖X‖ * ‖X⁻¹‖ ≤ exp (2*C) := by
  have hp := window_strict ht hx
  have hl := hx.1
  have hu := hx.2
  rw [smul_smul] at hl hu
  have hi : X⁻¹ ≤ (exp (-C)*t)⁻¹ • (1 : Op ι) := by
    rw [← scalar_inv (mul_pos (exp_pos _) ht),Matrix.nonsing_inv_eq_ringInverse,
      Matrix.nonsing_inv_eq_ringInverse]
    exact CStarAlgebra.ringInverse_le_ringInverse hl (scalar_strict (mul_pos (exp_pos _) ht) _)
  refine (mul_le_mul (scalar_norm (by positivity) hp.posSemidef.nonneg hu)
    (scalar_norm (by positivity) hp.inv.posSemidef.nonneg hi) (by positivity)
    (by positivity)).trans_eq ?_
  rw [exp_neg,two_mul,exp_add]
  field_simp

def refill (X : Op (ι × κ)) := liftR κ (trOut X)

theorem refill_left (W : Op ι) (X : Op (ι × κ)) :
    refill (liftR κ W * X) = liftR κ W * refill X := by
  rw [refill,refill,← lift_mul]
  exact congrArg (liftR κ) (trOut_left X W)

theorem refill_right (W : Op ι) (X : Op (ι × κ)) :
    refill (X * liftR κ W) = refill X * liftR κ W := by
  rw [refill,refill,← lift_mul]
  exact congrArg (liftR κ) (trOut_right X W)

theorem refill_amp (W : Op ι) (X : Op (ι × κ)) :
    refill (amp (liftR κ W) X) = amp (liftR κ W) (refill X) := by
  rw [amp,amp,← lift_adj,refill_right,refill_left]

theorem refill_comm (W : Op ι) (h : Commute (liftR κ W) U) : Commute (liftR κ W) (refill U) := by
  rw [Commute,SemiconjBy,← refill_right,← refill_left,h.eq]

theorem refill_scale (x : ℝ) (U : Op (ι × κ)) : refill (x • U) = x • refill U := by
  have he : trOut (x • U) = x • trOut U := by ext; simp [trOut,Finset.smul_sum]
  rw [refill,he]
  exact map_smul ((liftC κ).restrictScalars ℝ) x _

theorem refill_order (h : Window C U V) : Window C (refill U) (refill V) :=
  band_map refill (fun _ _ h => TwoD.B.lift_mono (trOut_mono h)) refill_scale h

theorem refill_one (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] :
    refill (1 : Op (ι × κ)) = (Fintype.card κ : ℝ) • (1 : Op (ι × κ)) := by
  have he : trOut (1 : Op (ι × κ)) = (Fintype.card κ : ℝ) • (1 : Op ι) := by
    ext i j
    by_cases hij : i = j <;> simp [trOut,Matrix.one_apply,hij]
  rw [refill,he,show ∀ x : ℝ, liftR κ (x • (1 : Op ι)) = x • liftR κ (1 : Op ι) from
    fun x => map_smul ((liftC κ).restrictScalars ℝ) x _,lift_one]

theorem refill_good [Nonempty κ] (h : Window C U 1) :
    (refill U).PosDef ∧ ‖refill U‖ * ‖(refill U)⁻¹‖ ≤ exp (2*C) := by
  have he := refill_order h
  rw [refill_one] at he
  have ht : 0 < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact ⟨window_strict ht he,scalar_condition ht he⟩

end TwoD.X
