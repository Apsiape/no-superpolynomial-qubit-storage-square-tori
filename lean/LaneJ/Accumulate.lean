import LaneJ.Inputs
import LaneJ.Four
import LaneJ.Order
import LaneJ.Project

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {L n h k : ℕ} {g : Mesh L n h} {d : Sites (Torus L)} {i : Torus n}
    {f : Frame d n} {b : Bool} {G₀ F E Z Y R : Alg d} {l u e x p q a : ℝ}
    {T : ℕ → Trial d}
open Real
set_option maxHeartbeats 1200000

theorem quad_pos {Q : Op ι} (hp : Q.PosSemidef) (X : Op ι) : 0 ≤ quad Q X :=
  eval_pos hp X

theorem quad_add (Q R X : Op ι) : quad (Q+R) X = quad Q X + quad R X := by
  simp only [quad,add_mul,trace_add,Complex.add_re]

theorem quad_scale (t : ℝ) (Q X : Op ι) : quad (t • Q) X = t * quad Q X := by
  rw [quad,smul_mul_assoc,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]; rfl

theorem quad_le {A B : Op ι} (h : A ≤ B) (X : Op ι) : quad A X ≤ quad B X := by
  have he := quad_pos (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)) X
  simp only [quad,sub_mul,trace_sub,Complex.sub_re] at he
  exact sub_nonneg.mp he

theorem quad_amp (Q K X : Op ι) : quad (K*Q*Kᴴ) X = quad Q (X*K) := by
  simp only [quad,conjTranspose_mul,mul_assoc]
  rw [trace_mul_comm K]
  simp only [mul_assoc]

theorem out_scale (ht : 0 ≤ a) (h : SingleOutput g f i b G₀ Z l u) :
    SingleOutput g f i b G₀ (a • Z) l u := by
  obtain ⟨P,hp,hs,hQ⟩ := h
  refine ⟨a • P,hp.smul ht,sup_smul _ hs,fun s X hx => ?_⟩
  have hd := hQ s X hx
  simp only [quad_scale,mul_smul_comm,smul_mul_assoc] at hd ⊢
  split_ifs at hd ⊢
  · rw [hd]
  · exact ⟨by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hd.1 ht,
      by rw [mul_left_comm u]; exact mul_le_mul_of_nonneg_left hd.2 ht⟩

theorem out_add (h : SingleOutput g f i b G₀ Z l u) (h' : SingleOutput g f i b G₀ Y l u) :
    SingleOutput g f i b G₀ (Z+Y) l u := by
  obtain ⟨P,hp,hs,hQ⟩ := h
  obtain ⟨A,ha,ht,hA⟩ := h'
  refine ⟨P+A,hp.add ha,sup_add hs ht,fun s X hx => ?_⟩
  have hd := hQ s X hx
  have he := hA s X hx
  simp only [mul_add,add_mul,quad_add] at hd he ⊢
  split_ifs at hd he ⊢
  · rw [hd,he]
  · exact ⟨add_le_add hd.1 he.1,add_le_add hd.2 he.2⟩

theorem out_empty : SingleOutput g f i b G₀ 0 l u := by
  refine ⟨0,PosSemidef.zero,sup_zero ..,fun s X hx => ?_⟩
  simp [quad]

theorem out_pool {late : Bool}
    (one : ∀ (r : ℕ) (P : Alg d), Trail d (chart g f i) k (54*h) P r → r ≤ 66*h →
      late = decide (60*h < r) →
      SingleOutput g f i b G₀ (branch h r (T r) P * (branch h r (T r) P)ᴴ) l u)
    (hs : Pool (chart g f i) h k T late Z) : SingleOutput g f i b G₀ Z l u := by
  induction hs with
  | empty => exact out_empty
  | win ht hr hw => exact one _ _ ht hr hw
  | plus _ _ ih ij => exact out_add ih ij
  | scale ht _ ih => exact out_scale ht ih

theorem first_ratio {A B C D : ℝ}
    (ht : A+B+C = D) (hp : 0 ≤ C) (hc : C ≤ e*D) :
    boundedRel e (A+B) D := by
  unfold boundedRel
  constructor <;> linarith

theorem second_ratio {A B C D X Y : ℝ}
    (ht : A+B+C = D) (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hs : B+C ≤ p*D) (he : 0 ≤ x) (hy : 0 ≤ q)
    (hx : (1-x)*A ≤ X ∧ X ≤ (1+x)*A) (hz : 0*B ≤ Y ∧ Y ≤ q*B) :
    boundedRel (x+p+q*p) (X+Y) D := by
  have hd : 0 ≤ D := by linarith
  have hpd : 0 ≤ p*D := by linarith
  have h1 := mul_nonneg hy hpd
  have h2 := mul_le_mul_of_nonneg_left (show A ≤ D by linarith) he
  have h3 := mul_le_mul_of_nonneg_left (show B ≤ p*D by linarith) hy
  unfold boundedRel
  constructor <;> linarith

theorem protect_totals {η ρ : ℝ} (hη : 0 ≤ η) (hρ : 0 ≤ ρ)
    (hw : f.patch i = G₀ * (F*Fᴴ) * G₀ᴴ)
    (ht : Totals (chart g f i) h k F T e E Y R)
    (h₁ : SingleOutput g f i b G₀ E (1-η) (1+η))
    (h₂ : SingleOutput g f i b G₀ Y 0 ρ) :
    ∃ P, Protects g f i b e (η+exp (-√h)+ρ*exp (-√h)) P := by
  obtain ⟨P,hp,hs,hQ⟩ := h₁
  obtain ⟨A,ha,hu,hA⟩ := h₂
  refine ⟨P+A,hp.add ha,sup_add hs hu,fun s X hx => ?_⟩
  have hd := hQ s X hx
  have hm := hA s X hx
  let U := X*G₀
  have ht' := congrArg (fun Z => quad Z U) ht.exactSum
  simp only [quad_add] at ht'
  have hp₁ := quad_pos ht.positive.1 U
  have hp₂ := quad_pos ht.positive.2.1 U
  have hp₃ := quad_pos ht.positive.2.2 U
  have hh := quad_le (psd_iff.mp ht.reached) U
  have hh' := quad_le (psd_iff.mp ht.discarded) U
  rw [quad_add,quad_scale] at hh
  rw [quad_scale] at hh'
  rw [quad_add,hw,quad_amp]
  simp only [quad_amp] at hd hm
  split_ifs at hd hm ⊢
  · rw [hd,hm]
    exact first_ratio ht' hp₃ hh'
  · exact second_ratio ht' hp₁ hp₂ hp₃ hh hη hρ hd hm

end TwoD.J
