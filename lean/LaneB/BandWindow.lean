import LaneB.Window
import LaneB.Visible
import LaneB.AuxBand
import LaneB.AuxTrace
import LaneB.AuxRestore
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {τ : Type} [Fintype τ] [DecidableEq τ]

theorem visible_external (d : Sites S) (τ : Type) [Fintype τ] [DecidableEq τ] :
    Visible (d := d) (external τ) :=
  ⟨external_one,external_mul,external_adj,external_norm⟩

def bothSides (τ κ : Type) [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] :
    Op ι →L[ℂ] Op ((τ × ι) × κ) :=
  (liftC κ).comp (external (ι := ι) τ)

theorem visible_sides (d : Sites S) (τ κ : Type) [Fintype τ] [DecidableEq τ]
    [Fintype κ] [DecidableEq κ] : Visible (d := d) (bothSides τ κ) := by
  have h : ∀ X : Alg d, bothSides τ κ X = liftR κ (external τ X) := fun _ => rfl
  exact ⟨by rw [h,external_one,lift_one], fun A B => by rw [h,h,h,external_mul,lift_mul],
    fun A => by rw [h,h,external_adj,lift_adj],
    fun X => by rw [h];exact (lift_norm _).trans (external_norm _)⟩

theorem window_global {π : Alg d →L[ℂ] Op ι} (hπ : Visible π)
    {A B : Alg d} {D : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian)
    {a R M : ℝ} (h : EchoWindow A B π D a R M) (ha' : 0 ≤ a)
    (hs : a*R ≤ 1) (hm : 0 ≤ M) (t : ℝ) :
    ‖similarity D (π (echo A B t))‖ ≤ 2*Real.exp (M*(1+|t|)) := by
  rcases le_total |t| R with ht|ht
  · have hx := (h.1 t ht).trans ((mul_le_mul_of_nonneg_left ht ha').trans hs)
    rw [distortion_apply] at hx
    have hy := unitary_bound (visible_unit hπ (echo_unitary ha hb t))
    linarith [norm_sub_norm_le (similarity D (π (echo A B t))) (π (echo A B t)),
      Real.one_le_exp (show 0 ≤ M*(1+|t|) by positivity)]
  · linarith [h.2 t ht,Real.exp_pos (M*(1+|t|))]

theorem window_growth {A B Y : Alg d} {P : Op (τ × Config d)}
    (ha : A.IsHermitian) (hb : B.IsHermitian)
    {a R M : ℝ} (ha' : 0 ≤ a) (hs : a*R ≤ 1) (hm : 0 ≤ M)
    (h₁ : EchoWindow A B (external τ) (external τ Y*P) a R M)
    (h₂ : EchoWindow B A (external τ) (external τ Y*P) a R M) :
    AuxGrowth A B Y P (4*Real.exp (2*M)) (2*M) := by
  intro t
  have h1 := window_global (visible_external d τ) ha hb h₁ ha' hs hm t
  have h2 := window_global (visible_external d τ) hb ha h₂ ha' hs hm t
  apply (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq
  rw [show 2*M = M+M by ring,add_mul,Real.exp_add M,Real.exp_add (M * _),mul_add M,
    mul_one,Real.exp_add]
  ring

theorem window_far {A B Y : Op ι} {W : Op (ι × κ)} {P : Op (τ × ι)}
    {a R M : ℝ}
    (h₁ : EchoWindow A B (bothSides τ κ) (surround τ W*liftR κ P) a R M)
    (h₂ : EchoWindow B A (bothSides τ κ) (liftR κ (external τ Y)*liftR κ P) a R M) :
    ExternalFar A B Y W (liftR κ P) R (Real.exp (2*M)) (2*M) := by
  intro t ht
  apply (mul_le_mul (h₁.2 t ht) (h₂.2 t ht) (norm_nonneg _) (Real.exp_pos _).le).trans_eq
  rw [← Real.exp_add,← Real.exp_add]
  congr 1
  ring

def LocalTrunc (A B J Y : Op ι) (W : Op (ι × κ)) (a R : ℝ) :=
  ∀ t : ℝ, |t| ≤ R → ∃ Z ∈ unitary (Op ι), ‖echo A B t-Z‖ ≤ a*|t| ∧
    Commute (liftR κ Z) (linkRec (boltz (1/2) J) Y W) ∧
    Commute (liftR κ Z) (shortRec (boltz (1/2) J) Y W)

theorem window_near {A B J Y : Op ι} {W : Op (ι × κ)} {P : Op (τ × ι)}
    {a R M : ℝ} (ha : 0 ≤ a)
    (h₁ : EchoWindow A B (bothSides τ κ) (surround τ W*liftR κ P) a R M)
    (h₂ : EchoWindow B A (bothSides τ κ) (liftR κ (external τ Y)*liftR κ P) a R M)
    (h₃ : LocalTrunc A B J Y W a R) :
    ExternalNear A B Y W (liftR κ P) (linkRec (boltz (1/2) J) Y W) R (a*R) ∧
    ∀ t : ℝ, |t| ≤ R → ∃ Z ∈ unitary (Op ι), ‖echo A B t-Z‖ ≤ a*R ∧
      Commute (liftR κ Z) (shortRec (boltz (1/2) J) Y W) := by
  constructor
  · intro t ht
    have h := mul_le_mul_of_nonneg_left ht ha
    obtain ⟨Z,hZ,he,hl,_⟩ := h₃ t ht
    exact ⟨(h₁.1 t ht).trans h,(h₂.1 t ht).trans h,Z,hZ,he.trans h,hl⟩
  · intro t ht
    obtain ⟨Z,hZ,he,_,hs⟩ := h₃ t ht
    exact ⟨Z,hZ,he.trans (mul_le_mul_of_nonneg_left ht ha),hs⟩


end TwoD.B
