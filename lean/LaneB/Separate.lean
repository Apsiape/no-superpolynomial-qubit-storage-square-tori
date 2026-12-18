import LaneB.BandInput
import LaneB.TrialCorrect
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {L h r k : ℕ} {e : Sites (Torus L)} {Z : Finset (Torus L)}
  {v : TwoD.J.Visible} {a : Axes (Torus L)} {m : BandModel e Z v}
  {H : ℝ} {o : Torus L}

def separate (d : Sites S) (s : Finset S) : Config d ≃ (Piece d s × Piece d sᶜ) where
  toFun i := (restrictCfg s i,restrictCfg sᶜ i)
  invFun p := fun x => if hx : x ∈ s then p.1 ⟨x,hx⟩ else p.2 ⟨x,Finset.mem_compl.mpr hx⟩
  left_inv i := by
    funext x
    dsimp only [restrictCfg]
    split <;> rfl
  right_inv p := by
    apply Prod.ext
    · funext x
      simp [restrictCfg,x.property]
    · funext x
      simp [restrictCfg,Finset.mem_compl.mp x.property]

theorem separate_embed (d : Sites S) (s : Finset S) (X : Op (Piece d s)) :
    embed d s X = (liftR (Piece d sᶜ) X).submatrix (separate d s) (separate d s) := by
  ext i j
  have h : (∀ x ∉ s, i x = j x) ↔ restrictCfg sᶜ i = restrictCfg sᶜ j := by
    constructor
    · exact fun h => funext fun x => h x (Finset.mem_compl.mp x.property)
    · exact fun h x hx => congrFun h ⟨x,Finset.mem_compl.mpr hx⟩
  change (if ∀ x ∉ s, i x = j x then X (restrictCfg s i) (restrictCfg s j) else 0) =
    X (restrictCfg s i) (restrictCfg s j) * (1 : Op (Piece d sᶜ)) (restrictCfg sᶜ i) (restrictCfg sᶜ j)
  simp only [Matrix.one_apply,h,mul_ite,mul_one,mul_zero]

def wholeSpace (m : BandModel e Z v) : (Fin v.z × Piece e Zᶜ) ≃ Config e :=
  (Equiv.prodCongr m.coord (Equiv.refl _)).trans (separate e Z).symm

theorem whole_sheet (m : BandModel e Z v) (T : Op (Fin v.z)) :
    (TwoD.J.onSheet m T).submatrix (wholeSpace m) (wholeSpace m) = liftR (Piece e Zᶜ) T := by
  rw [TwoD.J.onSheet,separate_embed]
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [Matrix.submatrix_apply,wholeSpace,liftR]

def alongEquiv (p : κ ≃ ι) : Op ι →L[ℝ] Op κ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X => X.submatrix p p
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

theorem along_exp (p : κ ≃ ι) (X : Op ι) :
    (NormedSpace.exp X).submatrix p p = NormedSpace.exp (X.submatrix p p) := by
  have h := exp_map_series (alongEquiv p) X
  have h₁ : (1 : Op ι).submatrix p p = 1 := by ext; simp [Matrix.one_apply]
  have he (n : ℕ) : (X^n).submatrix p p = (X.submatrix p p)^n := by
    induction n with
    | zero => rw [pow_zero,pow_zero,h₁]
    | succ n ih => rw [pow_succ,pow_succ,← ih,Matrix.submatrix_mul_equiv]
  change HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • (X^n).submatrix p p)
    ((NormedSpace.exp X).submatrix p p) at h
  simp_rw [he] at h
  have h₂ := NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (X.submatrix p p)
  rw [NormedSpace.expSeries_apply_eq'] at h₂
  exact h.unique h₂

theorem whole_boltz (hf : BandForm a o h r k H m) (t : ℝ) :
    (boltz t (energy m.interaction)).submatrix (wholeSpace m) (wholeSpace m) =
      liftR (Piece e Zᶜ) (boltz t m.K) := by
  rw [← hf.isolated.2,lift_boltz,← whole_sheet,boltz,boltz,along_exp]
  rfl


end TwoD.B
