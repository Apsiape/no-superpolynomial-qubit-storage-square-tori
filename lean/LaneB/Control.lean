import LaneB.StateTransfer
import LaneB.Register
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {τ : Type} [Fintype τ] [DecidableEq τ]

def control (A : τ → Op ι) : Op (τ × ι) :=
  Matrix.of fun i j => if i.1 = j.1 then A i.1 i.2 j.2 else 0

theorem control_diag (A : τ → Op ι) (a : τ) : subBlock (control A) a a = A a := by
  ext i j
  simp [control,subBlock]

theorem control_mul (A B : τ → Op ι) :
    control A * control B = control (fun i => A i * B i) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases h : a = b <;> simp [control,Matrix.mul_apply,Fintype.sum_prod_type,h]

theorem control_sub (A B : τ → Op ι) :
    control A - control B = control (fun i => A i-B i) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases h : a = b <;> simp [control,h]

theorem control_adj (A : τ → Op ι) : (control A)ᴴ = control (fun i => (A i)ᴴ) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases h : a = b
  · simp [control,h]
  · simp [control,h,Ne.symm h]

theorem control_one : control (fun _ : τ => (1:Op ι)) = 1 := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp [control,Matrix.one_apply,ite_and]

theorem control_pos {A : τ → Op ι} (ha : ∀ a, 0 ≤ A a) : 0 ≤ control A := by
  let B := fun i => CFC.sqrt (A i)
  have he : control A = control B * (control B)ᴴ := by
    rw [control_adj,control_mul]
    exact congrArg control (funext fun i => (sqrt_gram (A i) (ha i)).symm)
  rw [he]
  exact (posSemidef_self_mul_conjTranspose _).nonneg

theorem control_mono {A B : τ → Op ι} (h : ∀ a, A a ≤ B a) : control A ≤ control B := by
  rw [← sub_nonneg,control_sub]
  exact control_pos fun i => sub_nonneg.mpr (h i)

theorem control_norm {A : τ → Op ι} (h : ∀ a, ‖A a‖ ≤ 1) : ‖control A‖ ≤ 1 := by
  apply norm_of_gram _ _ zero_le_one
  rw [control_adj,control_mul,one_pow,one_smul,← control_one]
  apply control_mono
  intro a
  simpa using gram_bound _ 1 (h a)

theorem control_HC {A : τ → Op ι} (h : ∀ a, HC (A a)) : HC (control A) :=
  ⟨(control_adj _).trans (congrArg control (funext fun i => (h i).1.eq)),
    control_norm (fun a => (h a).2)⟩

theorem control_trace (D : Op (τ × ι)) (A : τ → Op ι) :
    mass (D * control A) = ∑ a, mass (subBlock D a a * A a) := by
  simp [mass,trace,Matrix.mul_apply,Fintype.sum_prod_type,control,Complex.re_sum,subBlock]

theorem control_cost {D : Op (τ × ι)} (hd : 0 ≤ D) {W : τ → Op ι} (hw : ∀ i, 0 ≤ W i)
    {p : τ → ℝ} (h : ∀ i, subBlock D i i = p i • W i) (A : τ → Op ι) :
    stateCost D (control A) ^ 2 = ∑ i, p i * stateCost (W i) (A i)^2 := by
  rw [state_sq hd,control_adj,control_mul,control_trace]
  apply Finset.sum_congr rfl
  intro i _
  rw [h,Matrix.smul_mul,mass_smul,state_sq (hw i)]

theorem control_gap {D : Op (τ × ι)} (hd : 0 ≤ D) {W : τ → Op ι} (hw : ∀ i, 0 ≤ W i)
    {p : τ → ℝ} (h : ∀ i, subBlock D i i = p i • W i) (A B : τ → Op ι) :
    gapCost D (control A) (control B) ^ 2 = ∑ i, p i * gapCost (W i) (A i) (B i)^2 := by
  rw [gapCost,control_sub]
  exact control_cost hd hw h _


end TwoD.B
