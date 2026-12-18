import LaneJ.Inputs
import LaneB.BoundaryStep
import LaneB.BandWindow
import LaneB.Regional
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J

theorem quad_scale (t : ℝ) (A T : Op ι) : quad (t • A) T = t * quad A T := by
  simp [quad,trace_smul]

theorem quad_add (A B T : Op ι) : quad (A+B) T = quad A T + quad B T := by
  simp [quad,add_mul]

theorem quad_sub (A B T : Op ι) : quad (A-B) T = quad A T - quad B T := by
  simp [quad,sub_mul]

theorem quad_sum {I : Type} (s : Finset I) (A : I → Op ι) (T : Op ι) :
    quad (∑ i ∈ s, A i) T = ∑ i ∈ s, quad (A i) T := by
  simp [quad,Matrix.sum_mul,trace_sum]

theorem quad_amp (A T : Op ι) : quad A T = mass (amp T A) := by
  rw [quad,mass,amp,← mul_assoc,Matrix.trace_mul_cycle]

theorem quad_nn {A : Op ι} (ha : A.PosSemidef) (T : Op ι) : 0 ≤ quad A T := by
  rw [quad_amp]
  exact (Complex.nonneg_iff.mp (ha.mul_mul_conjTranspose_same T).trace_nonneg).1

theorem quad_pos {A : Op ι} (ha : A.IsHermitian) (h : ∀ T, 0 ≤ quad A T) : A.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨ha,fun x => ?_⟩
  let X := vecMulVec x (star x)
  have he : star x ⬝ᵥ A *ᵥ x = trace (A*X) := by
    rw [dotProduct_comm,mul_vecMulVec,trace_vecMulVec]
  rw [he,Complex.nonneg_iff]
  constructor
  · have h' := h (CFC.sqrt X)ᴴ
    rwa [quad,conjTranspose_conjTranspose,sqrt_gram X (posSemidef_vecMulVec_self_star x).nonneg] at h'
  · have hx : Xᴴ = X := (posSemidef_vecMulVec_self_star x).isHermitian
    symm
    apply Complex.conj_eq_iff_im.mp
    change star _ = _
    rw [← trace_conjTranspose,conjTranspose_mul,hx,ha.eq,trace_mul_comm]

set_option maxHeartbeats 600000 in
theorem avg_trace (s : Finset S) (A : Alg d) : trace (averageOut s A) = trace A := by
  have he (x : S) (B : Alg d) : trace (twirl x B) = trace B := by
    have hm := congrArg (fun X => trace (X * B)) (twirl_one d x)
    simp only [one_mul,mul_one,twirl,smul_mul_assoc,Matrix.sum_mul,trace_smul,trace_sum] at hm
    rw [twirl,trace_smul]
    simp only [trace_sum]
    rw [Finset.sum_comm]
    refine Eq.trans ?_ hm
    apply congrArg (fun z : ℂ => (d.dim x : ℝ)⁻¹ • z)
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [trace_mul_cycle]
  induction s using Finset.induction_on with
  | empty => rw [avg_empty]
  | @insert x s hx ih => rw [avg_insert hx,he,ih]

theorem avg_positive (s : Finset S) {A : Alg d} (h : 0 ≤ A) : 0 ≤ averageOut s A := by
  induction s using Finset.induction_on with
  | empty => rwa [avg_empty]
  | @insert x s hx ih => rw [avg_insert hx,twirl_pull];exact pull_pos _ ih

theorem avg_pair (s : Finset S) (A B : Alg d) :
    trace (averageOut s A * B) = trace (A * averageOut s B) := by
  rw [← avg_trace s (averageOut s A * B),← avg_trace s (A * averageOut s B),
    (avg_bimodule (avg_support _ _) _).1,(avg_bimodule (avg_support _ _) _).2]

theorem shadow_quad {s : Finset S} (A : Alg d) {T : Alg d} (ht : Supported d s T) :
    quad (averageOut sᶜ A) T = quad A T := by
  have hh : Supported d (sᶜ)ᶜ (Tᴴ*T) := by
    simpa using (supported_prod _ _ _ _ (supported_adjoint ht) ht).1
  rw [quad,avg_pair,avg_fixed hh,quad]

theorem shadow_support {s : Finset S} {A : Alg d} (ha : Supported d s A) (t : Finset S) :
    Supported d s (averageOut t A) := by
  have hh : Supported d (sᶜ)ᶜ A := by simpa
  rw [← avg_fixed hh,avg_comm]
  simpa using avg_support sᶜ (averageOut t A)

theorem sqrt_support {s : Finset S} {A : Alg d} (ha : Supported d s A) :
    Supported d s (CFC.sqrt A) := by
  apply support_iff_miss.mpr
  intro x hx i j
  exact (support_iff_miss.mp ha x hx i j).cfcₙ_nnreal NNReal.sqrt

theorem shadow_pos {s : Finset S} {A : Alg d} (ha : A.IsHermitian) (hs : Supported d s A)
    (h : ∀ T : Alg d, Supported d s T → 0 ≤ quad A T) : A.PosSemidef := by
  apply quad_pos ha
  intro T
  let Z := averageOut sᶜ (Tᴴ*T)
  have hz : 0 ≤ Z := avg_positive _ (posSemidef_conjTranspose_mul_self _).nonneg
  have hZ : Supported d s Z := by simpa [Z] using avg_support sᶜ (Tᴴ*T)
  have he := h _ (supported_adjoint (sqrt_support hZ))
  have hh : Supported d (sᶜ)ᶜ A := by simpa
  rwa [quad,conjTranspose_conjTranspose,sqrt_gram Z hz,show Z = averageOut sᶜ (Tᴴ*T) from rfl,
    ← avg_pair,avg_fixed hh] at he


end TwoD.B
