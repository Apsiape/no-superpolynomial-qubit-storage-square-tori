import LaneD.Klein
import LaneB.Partition
import LaneB.Lift
import LaneB.ScalarOffsets
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

open TwoD.B

theorem gibbs_pd [Nonempty ι] {H : Op ι} (hh : H.IsHermitian) (β : ℝ) :
    (gibbs β H).PosDef := (boltz_pd hh _).smul (inv_pos.mpr (partition_pos hh β))

theorem log_gibbs [Nonempty ι] {H : Op ι} (hh : H.IsHermitian) (β : ℝ) :
    CFC.log (gibbs β H) = -(Real.log (partition β H)) • (1 : Op ι) + (-β) • H := by
  have ha : IsSelfAdjoint ((-β) • H) :=
    hh.smul (show IsSelfAdjoint (-β) by simp [IsSelfAdjoint])
  rw [gibbs,CFC.log_smul' _ (inv_pos.mpr (partition_pos hh β))
    (boltz_pd hh β).isStrictlyPositive,boltz,CFC.log_exp _ ha,Real.log_inv,
    Algebra.algebraMap_eq_smul_one]

theorem norm_log_gibbs [Nonempty ι] {H : Op ι} (hh : H.IsHermitian) :
    ‖CFC.log (gibbs 1 H)‖ ≤ 2 * ‖H‖ + Real.log (Fintype.card ι) := by
  have hb := partition_log hh (show (0 : Op ι).IsHermitian from isHermitian_zero)
  rw [partition_zero,sub_zero] at hb
  have hn : 0 ≤ Real.log (Fintype.card ι) := Real.log_nonneg
    (by exact_mod_cast Fintype.card_pos (α := ι))
  rw [log_gibbs hh]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_one,mul_one,norm_neg,Real.norm_eq_abs,neg_smul,one_smul,norm_neg]
  exact (abs_le.mpr (by constructor <;> linarith [abs_le.mp hb |>.1,abs_le.mp hb |>.2]) :
    |Real.log (partition 1 H)| ≤ 2 * ‖H‖ + Real.log (Fintype.card ι) - ‖H‖) |>
    fun h => by linarith

theorem log_mass_nonpos {X : Op ι} (hx : X.PosDef) (ht : trace X = 1) :
    mass (X * CFC.log X) ≤ 0 := by
  let U := (log_herm X).eigenvectorUnitary
  let x := (log_herm X).eigenvalues
  have hn : mass (rotate U X) = 1 := by rw [rotate_mass,mass,ht,Complex.one_re]
  rw [exp_diag hx] at hn
  simp only [mass,trace,diag_apply,realDiag,diagonal_apply_eq,Complex.re_sum,Complex.ofReal_re] at hn
  rw [← rotate_mass U,map_mul,exp_diag hx,rotate_diag (log_herm X)]
  simp only [mass,trace,diag_apply,realDiag,diagonal_mul,diagonal_apply_eq,Complex.re_sum,
    Complex.re_ofReal_mul,Complex.ofReal_re]
  refine Finset.sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
  rw [← Real.exp_le_exp, Real.exp_zero, ← hn]
  exact Finset.single_le_sum (f := fun j => Real.exp (x j)) (fun _ _ => (Real.exp_pos _).le) hi

theorem entropy_cost [Nonempty ι] {K X : Op ι} (hk : K.IsHermitian)
    (hx : X.PosDef) (ht : trace X = 1) :
    relEnt X (gibbs 1 K) ≤ 2 * ‖K‖ + Real.log (Fintype.card ι) := by
  have h := trace_test hx.posSemidef.nonneg (log_herm (gibbs 1 K))
  have h' := log_mass_nonpos hx ht
  have hl := norm_log_gibbs hk
  rw [relEnt,mul_sub,mass,trace_sub,Complex.sub_re,trace_mul_comm X (CFC.log (gibbs 1 K))]
  rw [mass,mass,ht,Complex.one_re,mul_one] at h
  exact (sub_le_sub h' (abs_le.mp h).1).trans (by simpa only [zero_sub,neg_neg] using hl)

def thermalJoint (κ : Type) [Fintype κ] [DecidableEq κ] (β : ℝ) (H : Op ι) :=
  (Fintype.card κ : ℝ)⁻¹ • liftR κ (gibbs β H)

theorem thermalJoint_eq (β : ℝ) (H : Op ι) :
    thermalJoint κ β H = gibbs 1 (liftR κ (β • H)) := by
  have hb : boltz 1 (liftR κ (β • H)) = liftR κ (boltz β H) := by
    rw [← lift_boltz,boltz,smul_smul,neg_one_mul,boltz]
  have hp : partition 1 (liftR κ (β • H)) = partition β H * Fintype.card κ := by
    rw [partition,hb,liftR,trace_kronecker,trace_one,Complex.mul_re]
    simp [partition]
  rw [thermalJoint,gibbs,gibbs,hp,hb,_root_.mul_inv_rev,liftR,smul_kronecker,smul_smul,liftR]

theorem gibbs_shift (β : ℝ) (H : Op ι) (r : ℝ) :
    gibbs β (H + r • 1) = gibbs β H := by
  have hp : partition β (H + r • 1) = Real.exp (-β*r) * partition β H := by
    rw [partition,boltz_shift,trace_smul,Complex.real_smul,Complex.re_ofReal_mul,partition]
  rw [gibbs,hp,boltz_shift,smul_smul,_root_.mul_inv_rev,mul_assoc,inv_mul_cancel₀ (Real.exp_pos _).ne',
    mul_one,gibbs]

theorem joint_cost [Nonempty ι] [Nonempty κ] {H : Op ι} (hh : H.IsHermitian) (β : ℝ)
    {X : Op (ι × κ)} (hx : X.PosDef) (ht : trace X = 1) :
    relEnt X (thermalJoint κ β H) ≤
      2 * ‖β • H‖ + Real.log (Fintype.card ι) + Real.log (Fintype.card κ) := by
  have hk : (β • H).IsHermitian := hh.smul (show IsSelfAdjoint β by simp [IsSelfAdjoint])
  rw [thermalJoint_eq]
  apply (entropy_cost (lift_herm hk) hx ht).trans
  rw [Fintype.card_prod,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),add_assoc]
  gcongr
  exact lift_norm _

end TwoD.D
