import LaneB.RimBudget
import LaneB.RimState
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
set_option linter.unusedSectionVars false
open TwoD.J
variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

variable {L h k n m d₀ z : ℕ} {e : Sites (Torus L)} {s : Finset (Torus L)}
  {r J β : ℝ} {F : Interaction e}
variable {b : CoastParams} {p : Coast s b.span ⌈b.range⌉₊ h k}
  {q : Config e ≃ (ι × κ)} {P Y : Op ι} {W : Op (ι × κ)}
theorem rotation_local (U : Matrix.unitaryGroup (Config d) ℂ) {w : Finset S}
    (hu : Supported d w (U : Alg d)) {X : Alg d} (hx : Supported d w X) :
    Supported d w (rotate (star U) X) := by
  rw [rotate,Unitary.conjStarAlgAut_star_apply,
    show star ((star U : unitary (Alg d)) : Alg d) = (U : Alg d) from star_star _]
  exact support_pair (support_pair hu hx) (supported_adjoint hu)

theorem scaled_gram (U : Matrix.unitaryGroup ι ℂ) (t : ℝ) (X : Op ι) :
    zGram (rotate U (t • X)) = t^2 • zGram (rotate U X) := by
  have he : rotate U (t • X) = t • rotate U X := by
    simp only [rotate,Unitary.conjStarAlgAut_star_apply,mul_smul_comm,smul_mul_assoc]
  rw [he,zGram,conjTranspose_smul,star_trivial,smul_mul_assoc,mul_smul_comm,smul_smul,pow_two]
  rfl

theorem scaled_restore {Z C : Op (ι × κ)} {a : ℝ}
    (h : Close a (amp C (liftR κ (trOut Z))) Z) {t : ℝ} (ht : 0 ≤ t) :
    Close a (amp C (liftR κ (trOut (t • Z)))) (t • Z) := by
  rw [trOut_smul,show liftR κ (t • trOut Z) = t • liftR κ (trOut Z) from
    map_smul ((liftC κ).restrictScalars ℝ) t _,amp_scalar]
  exact scale_close ht h

theorem norm_order {X Z : Op ι} {δ : ℝ} (hp : 0 ≤ Z) (h : Close (3*δ) X Z)
    (hd : 0 ≤ δ) (he : δ ≤ 1/6) :
    X ≤ (1+6*δ) • Z ∧ Z ≤ (1+6*δ) • X := by
  rw [Close,psd_iff,psd_iff] at h
  refine ⟨h.2.trans (smul_le_smul_of_nonneg_right (by linarith) hp),?_⟩
  have hh := smul_le_smul_of_nonneg_left h.1 (show 0 ≤ 1+6*δ by positivity)
  rw [smul_smul] at hh
  apply le_trans _ hh
  exact (one_smul ℝ Z).symm.le.trans (smul_le_smul_of_nonneg_right
    (by nlinarith [mul_nonneg hd (sub_nonneg.mpr he)]) hp)

theorem normalized_state {U : Matrix.unitaryGroup (Config e) ℂ} {X : Alg e} {Z : Op (ι × κ)}
    {δ : ℝ} (hp : 0 ≤ Z) (h : Close (3*δ) (zGram (rotate U X)) (inBasis q Z))
    (hd : 0 ≤ δ) (he : δ ≤ 1/6) (t : ℝ) :
    zGram (rotate U (t • X)) ≤ (1+6*δ) • inBasis q (t^2 • Z) ∧
      inBasis q (t^2 • Z) ≤ (1+6*δ) • zGram (rotate U (t • X)) := by
  rw [scaled_gram]
  have hz : 0 ≤ inBasis q (t^2 • Z) :=
    inBasis_le q (smul_nonneg (sq_nonneg t) hp)
  exact norm_order hz (scale_close (sq_nonneg t) h) hd he

end TwoD.B

