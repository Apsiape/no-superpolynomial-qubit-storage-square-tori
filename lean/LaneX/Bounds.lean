import LaneX.Funding
import LaneX.Undo
import LaneB.Regional

noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.X
open TwoD.B
open TwoD.J (Mesh Slots doubled drawn route layers original)

set_option linter.unusedSectionVars false

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {F : Interaction e}
variable {d₀ z m : ℕ} {r J β C c A B H Q q : ℝ} {t : PerRates}

set_option maxHeartbeats 480000


open Real
open TwoD.J (posSquare rotation)
set_option maxHeartbeats 580000
variable {X Y U : Op ι}
variable {a s : Finset (Torus L)} {P : Alg (doubled e)} {G K V W D : Alg e}

def Window (r : ℝ) (X Y : Op ι) := OrderBand (exp (-r)) (exp r) X Y

theorem window_chain (h₁ : Window A X Y) (h₂ : Window B Y U) : Window (A+B) X U := by
  rw [Window,neg_add,exp_add,exp_add]
  exact band_chain (by positivity) (by positivity) h₁ h₂

theorem window_id (X : Op ι) : Window 0 X X := by simp [Window,OrderBand]

theorem window_amp (h : Window A X Y) (U : Op ι) : Window A (amp U X) (amp U Y) :=
  band_amp U h

theorem window_more (h : Window A X Y) (hy : 0 ≤ Y) (hab : A ≤ B) : Window B X Y :=
  ⟨(smul_le_smul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg hab)) hy).trans h.1,
    h.2.trans (smul_le_smul_of_nonneg_right (exp_le_exp.mpr hab) hy)⟩

theorem window_low (h : Y ≤ exp A • X) : exp (-A) • Y ≤ X := by
  have ht := smul_le_smul_of_nonneg_left h (exp_pos (-A)).le
  rwa [smul_smul,← exp_add,neg_add_cancel,exp_zero,one_smul] at ht

theorem exp_sq (x : ℝ) : (exp x)^2 = exp (2*x) := by rw [pow_two,two_mul,exp_add]

theorem square_window (hx : Controlled A X) : Window (2*A) (posSquare X) 1 := by
  have hh := co_gram_bound _ _ hx.upper
  have hl := co_gram_bound _ _ hx.lower
  rw [exp_sq] at hh hl
  refine ⟨window_low ?_,hh⟩
  have ht : amp X (posSquare X⁻¹) ≤ amp X (exp (2*A) • (1 : Op ι)) := amp_mono X hl
  rwa [← square_mul,inv_r hx.unit,amp_scalar,posSquare,conjTranspose_one,mul_one,amp,mul_one] at ht

theorem eq_square (X Y : Op ι) : amp X (posSquare Y) = posSquare (X*Y) :=
  (square_mul ..).symm

theorem paired_window (hp : Cup e s P) (hw : Supported e sᶜ W) (hd : Supported e sᶜ D)
    (a : Finset (Torus L)) {l m n : ℝ} (hx : Controlled l (G*V))
    (hy : Controlled m (W*D)) (hk : Controlled n K) :
    Window ((2*l+2*m)+2*n) (pairedState a P G K V W D) 1 := by
  have he := merge_order hp (square_on (sup_mul hw hd)) (sup_one _ _) a
    (exp_pos _).le (exp_pos _).le zero_le_one (square_pos _) (square_window hx) (square_window hy)
  rw [merge_identity a hp,← exp_add,← exp_add,← neg_add] at he
  rw [pairedState,eq_square,eq_square]
  refine window_chain (window_amp he K) ?_
  rw [amp,mul_one]
  exact square_window hk

theorem pair_faithful (hp : Cup e s P) (hw : Supported e sᶜ W) (hd : Supported e sᶜ D)
    (a : Finset (Torus L)) (hx : IsUnit (G*V)) (hy : IsUnit (W*D)) (hk : IsUnit K) :
    ∃ x, Window x (pairedState a P G K V W D) 1 := by
  obtain ⟨l,hl⟩ := unit_controlled hx
  obtain ⟨m,hm⟩ := unit_controlled hy
  obtain ⟨n,hn⟩ := unit_controlled hk
  exact ⟨_,paired_window hp hw hd a hl hm hn⟩

theorem rotation_star (hu : rotation U) : rotation Uᴴ := by
  simpa [rotation] using And.intro hu.2 hu.1

theorem rotation_trans (hu : rotation U) : rotation Uᵀ := by
  rw [rotation,← rev_adj,← transpose_mul,← transpose_mul,hu.1,hu.2,transpose_one]
  exact ⟨rfl,rfl⟩

theorem rotation_small (hu : rotation U) : ‖U‖ ≤ 1 := by
  apply norm_of_gram U 1 zero_le_one
  simp [hu.2]

theorem window_turn (hu : rotation U) (h₁ : amp U X ≤ exp A • X) (h₂ : amp Uᴴ X ≤ exp A • X) :
    Window A (amp U X) X := by
  refine ⟨window_low ?_,h₁⟩
  have ht : amp U (amp Uᴴ X) ≤ amp U (exp A • X) := amp_mono U h₂
  rwa [← compose_amp,hu.1,amp_one,amp_scalar] at ht

theorem turn_square (hx : IsUnit X) (hu : rotation U)
    (h₁ : ‖similarity X U‖ ≤ exp A) (h₂ : ‖similarity X Uᴴ‖ ≤ exp A) :
    Window (2*A) (amp U (posSquare X)) (posSquare X) := by
  apply window_turn hu
  · rw [← exp_sq]; exact weighted_amp_bound hx h₁
  · rw [← exp_sq]; exact weighted_amp_bound hx h₂

end TwoD.X
