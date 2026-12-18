import LaneA.Spectral
import LaneA.Sech
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.A
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000


def Modes {E : Type} [AddCommMonoid E] [SMul ℂ E] (f : ℂ → E) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (B : I → E),
    ∀ z : ℂ, f z = ∑ i, Complex.exp (z * w i) • B i

theorem modes_const {E : Type} [AddCommMonoid E] [Module ℂ E] (X : E) :
    Modes (fun _ => X) := ⟨Unit,inferInstance,fun _ => 0,fun _ => X,fun z => by simp⟩

theorem modes_mul {f g : ℂ → Op ι} (hf : Modes f) (hg : Modes g) :
    Modes (fun z => f z * g z) := by
  obtain ⟨I,hI,u,A,hA⟩ := hf
  obtain ⟨J,hJ,v,B,hB⟩ := hg
  refine ⟨I × J,inferInstance,fun i => u i.1 + v i.2,fun i => A i.1 * B i.2,fun z => ?_⟩
  simp only [hA,hB,Fintype.sum_prod_type,Matrix.sum_mul,Matrix.mul_sum,smul_mul_assoc,
    mul_smul_comm,Complex.ofReal_add,mul_add,Complex.exp_add]
  simp only [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem modes_lin {E F : Type} [AddCommMonoid E] [Module ℂ E] [AddCommMonoid F] [Module ℂ F]
    (T : E →ₗ[ℂ] F) {f : ℂ → E} (hf : Modes f) : Modes (fun z => T (f z)) := by
  obtain ⟨I,hI,u,A,hA⟩ := hf
  refine ⟨I,hI,u,fun i => T (A i),fun z => ?_⟩
  simp only [hA,map_sum,map_smul]

theorem modes_trace {f : ℂ → Op ι} (hf : Modes f) : Modes (fun z => trace (f z)) :=
  modes_lin (Matrix.traceLinearMap ι ℂ ℂ) hf

theorem modes_move {H : Op ι} (hh : H.IsHermitian) (X : Op ι) :
    Modes (fun z => move H z X) := by
  let U := hh.eigenvectorUnitary
  let w (i : ι × ι) := hh.eigenvalues i.1 - hh.eigenvalues i.2
  let V (i : ι × ι) := single i.1 i.2 (rotate U X i.1 i.2)
  refine ⟨ι × ι,inferInstance,w,fun i => (rotate U).symm (V i),fun z => ?_⟩
  suffices ∀ A B : Op ι, rotate U A = rotate U B → A = B by
    apply this
    rw [map_sum,Fintype.sum_prod_type]
    simp only [map_smul,StarAlgEquiv.apply_symm_apply]
    ext i j
    rw [rotate_move hh]
    simp [V,w,Matrix.sum_apply,single_apply,ite_and,U]
  exact fun _ _ h => (rotate U).injective h

def line (β w : ℝ) (t : ℝ) := (kernel β t : ℂ) * Complex.exp (Complex.I*t*w)

theorem line_int {β : ℝ} (hb : 0 < β) (w : ℝ) : Integrable (line β w) := by
  have hp (t : ℝ) : β * Real.cosh (2*Real.pi*t/β) ≠ 0 :=
    mul_ne_zero hb.ne' (Real.cosh_pos _).ne'
  have hc : Continuous (line β w) := by unfold line kernel; fun_prop
  apply (kernel_int β hb).mono hc.aestronglyMeasurable
  exact Eventually.of_forall fun t => by
    simp [line,Complex.norm_exp,mul_assoc]

def quarter (β : ℝ) : ℂ := ((β/4:ℝ):ℂ)

theorem shift_atom {β : ℝ} (hb : 0 < β) (w : ℝ) (A : ℂ) :
    let f (z : ℂ) := Complex.exp (z*w) * A
    let g (t : ℝ) := (kernel β t : ℂ) * (f (Complex.I*t + quarter β) + f (Complex.I*t - quarter β))
    Integrable g ∧ (∫ t, g t) = f 0 := by
  intro f g
  have he (t : ℝ) : g t = line β w t * (((2 * Real.cosh (β*w/4) : ℝ) : ℂ) * A) := by
    have ha : (β*w/4 : ℝ) = β/4*w := by ring
    unfold g f line quarter
    rw [ha,Real.cosh_eq]
    push_cast
    rw [add_mul,sub_mul,sub_eq_add_neg,Complex.exp_add,Complex.exp_add]
    ring_nf
  rw [funext he]
  refine ⟨(line_int hb w).mul_const _,?_⟩
  have h0 := Complex.ofReal_ne_zero.mpr (mul_pos (by norm_num : (0:ℝ)<2)
    (Real.cosh_pos (β*w/4))).ne'
  rw [integral_mul_const,show (∫ t, line β w t) = _ from sech β hb w,inv_mul_cancel_left₀ h0]
  simp [f]

theorem shift_eval {β : ℝ} (hb : 0 < β) {f : ℂ → ℂ} (hf : Modes f) :
    let g (t : ℝ) := (kernel β t : ℂ) * (f (Complex.I*t + quarter β) + f (Complex.I*t - quarter β))
    Integrable g ∧ (∫ t, g t) = f 0 := by
  obtain ⟨I,hI,w,A,hA⟩ := hf
  simp only [hA,smul_eq_mul,← Finset.sum_add_distrib,Finset.mul_sum]
  refine ⟨integrable_finsetSum _ (fun i _ => (shift_atom hb (w i) (A i)).1),?_⟩
  rw [integral_finsetSum _ (fun i _ => (shift_atom hb (w i) (A i)).1)]
  exact Finset.sum_congr rfl fun i _ => (shift_atom hb (w i) (A i)).2

end TwoD.A

