import LaneB.EchoZ
import LaneB.Lift
import LaneB.EchoScale
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

def EchoWindow (A B : Op ι) (π : Op ι →L[ℂ] Op κ) (D : Op κ) (a R M : ℝ) :=
  (∀ t : ℝ, |t| ≤ R → ‖distortion D (π (echo A B t))‖ ≤ a*|t|) ∧
  ∀ t : ℝ, R ≤ |t| → ‖similarity D (π (echo A B t))‖ ≤ Real.exp (M*(1+|t|))

theorem window_bound {A B D : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian)
    {a R M c : ℝ} (hc : 0 ≤ c) (hr : 1 ≤ R) (hac : a ≤ c) (hm : 2*M ≤ c*Real.exp R)
    (h : EchoWindow A B (ContinuousLinearMap.id ℂ _) D a R M) :
    ∀ t : ℝ, ‖similarity D (echo A B t)‖ ≤ Real.exp (c*(Real.exp |t| *|t|)) := by
  intro t
  rcases le_total |t| R with ht|ht
  · have hg : ‖similarity D (echo A B t)-echo A B t‖ ≤ a * |t| := h.1 t ht
    have he := unitary_bound (echo_unitary ha hb t)
    have hx : a ≤ c * Real.exp |t| :=
      hac.trans (le_mul_of_one_le_right hc (Real.one_le_exp (abs_nonneg _)))
    apply le_trans _ (Real.add_one_le_exp _)
    linarith [norm_sub_norm_le (similarity D (echo A B t)) (echo A B t),
      mul_le_mul_of_nonneg_right hx (abs_nonneg t)]
  · apply (h.2 t ht).trans
    apply Real.exp_le_exp.mpr
    have hx := hm.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) hc)
    rcases le_total 0 M with hM|hM
    · nlinarith [mul_le_mul_of_nonneg_right hx (abs_nonneg t),
        mul_le_mul_of_nonneg_left (hr.trans ht) hM]
    · exact (mul_nonpos_of_nonpos_of_nonneg hM (by positivity)).trans (by positivity)

theorem window_polar {A B D : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hd : D.IsHermitian) (hi : IsUnit D)
    {a R M c : ℝ} (hc : 0 ≤ c) (hr : 1 ≤ R) (hac : a ≤ c) (hm : 2*M ≤ c*Real.exp R)
    (h : EchoWindow A B (ContinuousLinearMap.id ℂ _) D a R M) : EchoBound B A D c := by
  intro t
  have he : (D⁻¹)ᴴ = D⁻¹ := by
    symm
    apply Matrix.inv_eq_left_inv
    rw [← hd.eq,← conjTranspose_mul,hd.eq,inv_r hi,conjTranspose_one]
  rw [← Matrix.l2_opNorm_conjTranspose,conjTranspose_mul,conjTranspose_mul,he,hd.eq,
    echo_adj hb ha,← mul_assoc]
  exact window_bound ha hb hc hr hac hm h t

theorem lift_window {A B : Op ι} {D : Op (ι × κ)} {a R M : ℝ}
    (h : EchoWindow A B (liftC κ) D a R M) :
    EchoWindow (liftR κ A) (liftR κ B) (ContinuousLinearMap.id ℂ _) D a R M := by
  constructor
  · intro t ht
    rw [← lift_echo]
    exact h.1 t ht
  · intro t ht
    rw [← lift_echo]
    exact h.2 t ht

theorem windows_polar {A B Y : Op ι} {W : Op (ι × κ)} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hy : Y.IsHermitian) (hw : W.IsHermitian) (hY : IsUnit Y) (hW : IsUnit W)
    {a R M c : ℝ} (hc : 0 ≤ c) (hr : 1 ≤ R) (hac : a ≤ c) (hm : 2*M ≤ c*Real.exp R)
    (h₁ : EchoWindow A B (ContinuousLinearMap.id ℂ _) Y a R M)
    (h₂ : EchoWindow B A (ContinuousLinearMap.id ℂ _) Y a R M)
    (h₃ : EchoWindow A B (liftC κ) W a R M)
    (h₄ : EchoWindow B A (liftC κ) W a R M) : PolarTests A B Y W c :=
  ⟨window_polar hb ha hy hY hc hr hac hm h₂,window_polar ha hb hy hY hc hr hac hm h₁,
   window_polar (lift_herm hb) (lift_herm ha) hw hW hc hr hac hm (lift_window h₄),
   window_polar (lift_herm ha) (lift_herm hb) hw hW hc hr hac hm (lift_window h₃)⟩


end TwoD.B
