import LaneB.Discard
import LaneB.IslandStep
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


theorem discarded_one {C : Op (ι × κ)} {D T : Op (ι × κ)} {a b : ℝ}
    (ha : 0 ≤ a) (ht : 0 ≤ T) (hb : 0 ≤ b)
    (h : Close b (amp C (liftR κ (trOut D))) T) :
    pushState (reduced a C) D ≤ (1+b) • T := by
  rw [reduced,scaled_push (by positivity),discard_push]
  refine (smul_le_smul_of_nonneg_left (psd_iff.mp h.2) (by positivity : 0 ≤ (1+a)⁻¹)).trans ?_
  exact smul_le_of_le_one_left (smul_nonneg (by positivity) ht)
    (inv_le_one_of_one_le₀ (by linarith))

variable {τ : Type} [Fintype τ]

theorem fixed_order {V : τ → Op ι} {W : Op ι} (hw : hs W = 1)
    {a : ℝ} (h : pushState V (W*Wᴴ) ≤ (1+a^2) • (W*Wᴴ)) : AlmostFixed V W a := by
  intro A ha
  have hn : mass (W*Wᴴ) = 1 := by rw [mass_amp,← hs_sq,hw,one_pow]
  have hl : A ≤ ‖A‖ • (1 : Op ι) := by
    simpa only [Algebra.algebraMap_eq_smul_one] using
      IsSelfAdjoint.le_algebraMap_norm_self A ha.posSemidef.isHermitian
  have hm := mass_mul_mono hl (posSemidef_self_mul_conjTranspose W).nonneg
  rw [smul_mul_assoc,one_mul,mass_smul,hn,mul_one] at hm
  have ht := mass_mul_mono h ha
  rw [smul_mul_assoc,mass_smul] at ht
  have e (X : Op ι) : mass (X*A) = mass (A*X) := by rw [mass,trace_mul_comm,mass]
  rw [e,e (W*Wᴴ)] at ht
  exact ht.trans (by rw [add_mul,one_mul]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (sq_nonneg _))) 

theorem stationarity_transfer {V : τ → Op ι} {W D : Op ι} 
    (hw : hs W = 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hh : pushState V D ≤ (1+b) • D)
    (hd : W*Wᴴ ≤ (1+a) • D) (hd' : D ≤ (1+a) • (W*Wᴴ)) :
    AlmostFixed V W (Real.sqrt ((1+a)*(1+b)*(1+a)-1)) := by
  apply fixed_order hw
  rw [Real.sq_sqrt (by
    have h1 : 1 ≤ (1+a)*(1+b) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    exact sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le h1 (by linarith))),add_sub_cancel]
  have he (r : ℝ) : pushState V (r • D) = r • pushState V D := by
    simp only [pushState,Finset.smul_sum,Matrix.mul_smul,Matrix.smul_mul]
  have h := push_mono V hd
  rw [he] at h
  refine h.trans ?_
  have hc := smul_le_smul_of_nonneg_left (hh.trans
    (smul_le_smul_of_nonneg_left hd' (by positivity))) (show 0 ≤ 1+a by positivity)
  simpa only [smul_smul,mul_assoc] using hc


end TwoD.B
