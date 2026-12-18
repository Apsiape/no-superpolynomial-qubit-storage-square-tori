import LaneJ.Gather
import LaneJ.Tree

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {s t u v : Finset S} {A B X Y : Alg d}

open Real
set_option maxHeartbeats 1400000
variable {k r j p q h : ℕ} {a : Axes S} {P Q : Alg d}

variable {M C : ℝ} {F : Alg d} {T : ℕ → Trial d}


theorem mono_allowed (a : Axes S) (r : ℕ) : Monotone (allowed a r) := by
  intro i j hij x hx
  obtain ⟨hm,hr,hd⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hm,by omega,by omega⟩

theorem mono_four (a : Axes S) (r : ℕ) : Monotone (fourBalls a r) := by
  intro i j hij x hx
  obtain ⟨hm,hr,hq,hd⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hm,by omega,by omega,by omega⟩

theorem move_expansion (h : Trail d a k p P r) (hx : Expanded d (fourBalls a r) 12 X M) :
    Expanded d (allowed a r) 4 (P⁻¹*X*P) M := by
  have hl (A B : Alg d) : P⁻¹*(A+B)*P = P⁻¹*A*P + P⁻¹*B*P := by rw [mul_add,add_mul]
  have ht (j : ℕ) (Z : Alg d) (hz : Supported d (fourBalls a r j) Z) :
      Expanded d (allowed a r) 4 (P⁻¹*Z*P) (1*(exp (12*(j:ℝ))*‖Z‖)) := by
    obtain ⟨hs,hb⟩ := first_contact h hz
    apply Expanded.relax (.single (2*j) hs)
    rw [one_mul]
    apply (mul_le_mul_of_nonneg_left hb (exp_pos _).le).trans_eq
    rw [← mul_assoc,← exp_add]
    push_cast
    ring_nf
  simpa only [one_mul] using expanded_linear (fun A => P⁻¹*A*P) hl zero_le_one ht hx

def localRel (F : Alg d) (t : Trial d) (h r : ℕ) :=
  F⁻¹ * (leftRel t * trimmedF t h r)

def AtTrial (a : Axes S) (h k r : ℕ) (F : Alg d) (t : Trial d) (C : ℝ) :=
  let V := localRel F t h r
  (r ≤ 60*h → IsUnit V ∧ Expanded d (fourBalls a r) 12 V (exp (C*k)) ∧
      Expanded d (fourBalls a r) 12 V⁻¹ (exp (C*k))) ∧
  (60*h < r → Expanded d (fourBalls a r) 12 (V-1) (exp (-12*(k:ℝ))))

theorem express_V (hf : IsUnit F) (T : ℕ → Trial d) (x : Twig d a h k) :
    relTrial F T x = x.word⁻¹ * localRel F (T x.R) h x.R * x.word := by
  rw [relTrial,inv_prod hf (trail_unit x.hist),branch,localRel]
  simp only [mul_assoc]

theorem history_unit (hp : IsUnit P) (hx : IsUnit X) :
    IsUnit (P⁻¹*X*P) :=
  ((IsUnit.of_mul_eq_one P (inv_left hp)).mul hx).mul hp

theorem inv_conjugate (hp : IsUnit P) (hx : IsUnit X) :
    (P⁻¹*X*P)⁻¹ = P⁻¹*X⁻¹*P := by
  apply Matrix.inv_eq_left_inv
  rw [mul_assoc,← mul_assoc P,← mul_assoc P,inv_right hp,one_mul,← mul_assoc,
      mul_assoc P⁻¹,inv_left hx,mul_one,inv_left hp]

theorem late_gram (h : Expanded d (allowed a r) 4 (X-1) (exp (-12*(k:ℝ)))) (hk : 1 ≤ k) :
    ExpansionAt (opened a r k) (X*Xᴴ-1) (-4) k := by
  have hX := Expanded.add h (expanded_one d (allowed a r) 4)
  rw [sub_add_cancel] at hX
  have he := Expanded.add (expanded_mul (mono_allowed a r) (by norm_num) h (expanded_adj hX)) (expanded_adj h)
  rw [show (X-1)*Xᴴ+(X-1)ᴴ = X*Xᴴ-1 by rw [sub_mul,one_mul,conjTranspose_sub,conjTranspose_one]; abel] at he
  have hh : (X*Xᴴ-1).IsHermitian := by
    rw [IsHermitian,conjTranspose_sub,conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_one]
  refine gather (mono_allowed a r) he hh ?_
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have ha : exp (-12*(k:ℝ)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hb : 3 ≤ exp (4*(k:ℝ)) := by linarith [add_one_le_exp (4*(k:ℝ))]
  calc
    _ ≤ exp (-12*(k:ℝ))*exp (4*(k:ℝ)) := by nlinarith [exp_pos (-12*(k:ℝ))]
    _ = _ := by rw [← exp_add]; congr 1; ring

theorem history_ready (hf : IsUnit F) (hc : 0 ≤ C) (hk : 1 ≤ k)
    (x : Twig d a h k) (ht : AtTrial a h k x.R F (T x.R) C) :
    TrialReady (opened a x.R k) (relTrial F T x) (2*C+4) k (x.R ≤ 60*h) := by
  rw [express_V hf]
  have hp := trail_unit x.hist
  constructor
  · intro hr
    obtain ⟨hu,hl,hi⟩ := ht.1 hr
    refine ⟨history_unit hp hu,?_,?_⟩
    · rw [inv_conjugate hp hu]
      exact (expanded_norm (by norm_num) (move_expansion x.hist hi)).trans
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
    · have he := move_expansion x.hist hl
      apply gather (mono_allowed a x.R) (expanded_mul (mono_allowed a x.R) (by norm_num) he
        (expanded_adj he)) (posSemidef_self_mul_conjTranspose _).isHermitian
      rw [← exp_add]
      exact exp_le_exp.mpr (by linarith)
  · intro hr
    have he := move_expansion x.hist (ht.2 (lt_of_not_ge hr))
    rw [mul_sub,mul_one,sub_mul,inv_left hp] at he
    exact late_gram he hk

end TwoD.J
