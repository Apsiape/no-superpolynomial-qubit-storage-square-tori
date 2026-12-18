import LaneD.Slab
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

def kmsTest (τ ρ : Op ι) (z : ℂ) :=
  powM τ (-z/2) * powM ρ z * powM τ (-z/2)

def testWeight (τ ρ : Op ι) (z : ℂ) :=
  powM τ (z/2) * powM ρ (1-z) * powM τ (z/2)

def response (τ ρ : Op ι) (T : SuperC ι) (z : ℂ) :=
  trace (T (testWeight τ ρ z) * kmsTest τ ρ z)

theorem slab_test {l u : ℝ} (τ ρ : Op ι) : OnStrip l u (kmsTest τ ρ) := by
  have h := slab_pow (l := l) (u := u) τ (fun z => -z/2) (fun x => -x/2)
    (by fun_prop) (by fun_prop) (by intro z; simp)
  exact slab_mul (slab_mul h (slab_pow ρ id id differentiable_id continuous_id (fun _ => rfl))) h

theorem slab_weight {l u : ℝ} (τ ρ : Op ι) : OnStrip l u (testWeight τ ρ) := by
  have h := slab_pow (l := l) (u := u) τ (fun z => z/2) (fun x => x/2)
    (by fun_prop) (by fun_prop) (by intro z; simp)
  exact slab_mul (slab_mul h (slab_pow ρ (fun z => 1-z) (fun x => 1-x)
    (by fun_prop) (by fun_prop) (by intro z; simp))) h

theorem slab_response {l u : ℝ} (τ ρ : Op ι) (T : SuperC ι) :
    OnStrip l u (response τ ρ T) :=
  slab_trace (slab_mul (slab_map T (slab_weight τ ρ)) (slab_test τ ρ))

theorem test_zero (τ ρ : Op ι) : kmsTest τ ρ 0 = 1 := by simp [kmsTest,powM_zero]

theorem weight_zero (τ : Op ι) {ρ : Op ι} (hp : ρ.PosDef) :
    testWeight τ ρ 0 = ρ := by simp [testWeight,powM_zero,powM_one hp]

theorem weight_identity (τ : Op ι) {ρ : Op ι} (hp : ρ.PosDef) (z : ℂ) :
    trace (testWeight τ ρ z * kmsTest τ ρ z) = trace ρ := by
  rw [testWeight,kmsTest,← mul_assoc,← mul_assoc,
    mul_assoc _ (powM τ (z / 2)) (powM τ (-z / 2)),← powM_add,
    show z/2 + -z/2 = 0 by ring,powM_zero,mul_one,
    trace_mul_comm _ (powM τ (-z/2))]
  simp only [← mul_assoc,← powM_add,show -z/2 + z/2 = 0 by ring,powM_zero,one_mul,
    sub_add_cancel,powM_one hp]

theorem mid_weight (τ ρ : Op ι) {z : ℂ} (hz : z.re = 1/2) :
    testWeight τ ρ z = powM τ (1/2) * (kmsTest τ ρ z)ᴴ * powM τ (1/2) := by
  have he : star z = 1-z := by
    apply Complex.ext <;> simp [hz]; ring
  rw [testWeight,kmsTest,conjTranspose_mul,conjTranspose_mul,powM_adj,powM_adj,
    star_div₀,star_neg,star_ofNat,he]
  simp only [← mul_assoc,← powM_add,show (1:ℂ)/2 + -(1-z)/2 = z/2 by ring]
  rw [mul_assoc _ (powM τ (-(1-z)/2)),← powM_add,show -(1-z)/2 + 1/2 = z/2 by ring]

theorem test_deriv (τ ρ : Op ι) :
    HasDerivAt (kmsTest τ ρ) (CFC.log ρ - CFC.log τ) 0 := by
  have h : HasDerivAt (fun z : ℂ => powM τ (-z/2)) ((-1/2:ℂ) • CFC.log τ) 0 := by
    simpa only [neg_zero,zero_div,powM_zero,one_mul,Function.comp_def,Pi.neg_apply] using!
      (powM_deriv τ (-(0:ℂ)/2)).scomp 0 ((hasDerivAt_id' (0:ℂ)).neg.div_const 2)
  have hd := (h.fun_mul (powM_deriv ρ 0)).fun_mul h
  simp only [neg_zero,zero_div,powM_zero,one_mul,mul_one] at hd
  rw [add_comm _ (CFC.log ρ),add_assoc,← add_smul,show (-1/2:ℂ)+ -1/2 = -1 by norm_num,
    neg_one_smul,← sub_eq_add_neg] at hd
  exact hd

theorem response_deriv (τ : Op ι) {ρ : Op ι} (hp : ρ.PosDef)
    {T : SuperC ι} (ht : ∀ X, trace (T X) = trace X) :
    HasDerivAt (response τ ρ T) (trace ((T ρ - ρ) * (CFC.log ρ - CFC.log τ))) 0 := by
  have hw := (slab_weight (l := 0) (u := 1) τ ρ).1 0
  have h := hw.hasDerivAt.fun_mul (test_deriv τ ρ)
  have hm := (trC ι).hasFDerivAt.comp_hasDerivAt (0:ℂ) h
  have hi : HasDerivAt (fun z => trC ι (testWeight τ ρ z * kmsTest τ ρ z)) 0 0 := by
    simp only [trC_apply,weight_identity τ hp]
    exact hasDerivAt_const _ _
  have he := hm.unique hi
  simp only [trC_apply,test_zero,mul_one,weight_zero τ hp,trace_add] at he
  have h' := (T.hasFDerivAt.comp_hasDerivAt (0:ℂ) hw.hasDerivAt).fun_mul (test_deriv τ ρ)
  have hm' := (trC ι).hasFDerivAt.comp_hasDerivAt (0:ℂ) h'
  simp only [trC_apply,test_zero,mul_one,weight_zero τ hp,trace_add,ht,
    Function.comp_apply] at hm'
  rw [eq_neg_of_add_eq_zero_left he,add_comm,← sub_eq_add_neg] at hm'
  rw [sub_mul,trace_sub]
  exact hm'

end TwoD.D
