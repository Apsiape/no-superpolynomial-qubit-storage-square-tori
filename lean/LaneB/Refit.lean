import LaneB.TrialWindow
import LaneJ.Inputs
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {τ ι' κ' τ' : Type} [Fintype τ] [DecidableEq τ] [Fintype ι'] [DecidableEq ι']
  [Fintype κ'] [DecidableEq κ'] [Fintype τ'] [DecidableEq τ']

def refit (R : Channel ι κ) (u : ι' ≃ ι) (v : κ' ≃ κ) : Channel ι' κ' where
  count := R.count
  K := fun j => (R.K j).submatrix v u
  tp := by
    have he (j : Fin R.count) : ((R.K j).submatrix v u)ᴴ * (R.K j).submatrix v u =
        ((R.K j)ᴴ * R.K j).submatrix u u := by
      rw [show ((R.K j).submatrix v u)ᴴ = ((R.K j)ᴴ).submatrix u v from rfl]
      rw [Matrix.submatrix_mul_equiv]
    simp_rw [he]
    ext i j
    have h := congrArg (fun X : Op ι => X (u i) (u j)) R.tp
    simpa [Matrix.sum_apply,Matrix.one_apply] using h

theorem refit_act (R : Channel ι κ) (u : ι' ≃ ι) (v : κ' ≃ κ) (X : Op ι) :
    (refit R u v).act (X.submatrix u u) = (R.act X).submatrix v v := by
  have he (j : Fin R.count) : (R.K j).submatrix v u * X.submatrix u u * ((R.K j).submatrix v u)ᴴ =
      (R.K j * X * (R.K j)ᴴ).submatrix v v := by
    rw [show ((R.K j).submatrix v u)ᴴ = ((R.K j)ᴴ).submatrix u v from rfl]
    rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  ext i j
  simp only [Channel.act,refit,he,Matrix.sum_apply,submatrix_apply]
  rfl

def fitSpace (t : τ' ≃ τ) (u : ι' ≃ ι) (v : κ' ≃ κ) :=
  Equiv.prodCongr (Equiv.prodCongr t u) v

def fitMatrix (t : τ' ≃ τ) (u : ι' ≃ ι) (v : κ' ≃ κ) (X : Op ((τ × ι) × κ)) :=
  X.submatrix (fitSpace t u v) (fitSpace t u v)

theorem fit_inverse (t : τ' ≃ τ) (u : ι' ≃ ι) (v : κ' ≃ κ) (X : Op ((τ × ι) × κ)) :
    fitMatrix t.symm u.symm v.symm (fitMatrix t u v X) = X := by
  ext ⟨⟨i,j⟩,k⟩ ⟨⟨a,b⟩,c⟩
  simp [fitMatrix,fitSpace]

theorem recover_fit (R : Channel ι (ι × κ)) (t : τ' ≃ τ) (u : ι' ≃ ι) (v : κ' ≃ κ)
    (X : Op ((τ × ι) × κ)) :
    marginalRecover (refit R u (Equiv.prodCongr u v)) (fitMatrix t u v X) =
      fitMatrix t u v (marginalRecover R X) := by
  have he (i j : τ') :
      subBlock (trOut (fitMatrix t u v X)) i j =
        (subBlock (trOut X) (t i) (t j)).submatrix u u := by
    ext x y
    exact Equiv.sum_comp v (fun k => X ((t i,u x),k) ((t j,u y),k))
  ext ⟨⟨i,j⟩,k⟩ ⟨⟨a,b⟩,c⟩
  change (refit R _ _).act (subBlock (trOut (fitMatrix t u v X)) i a) (j,k) (b,c) = _
  rw [he,refit_act]
  rfl

theorem fit_close (t : τ' ≃ τ) (u : ι' ≃ ι) (v : κ' ≃ κ) {X Y : Op ((τ × ι) × κ)}
    {ε : ℝ} (h : Close ε X Y) : Close ε (fitMatrix t u v X) (fitMatrix t u v Y) :=
  ⟨Matrix.PosSemidef.submatrix h.1 (fitSpace t u v),Matrix.PosSemidef.submatrix h.2 (fitSpace t u v)⟩

theorem correct_of_channel (a : TwoD.J.Visible) {ε : ℝ}
    (t : Fin a.j ≃ τ) (u : Fin a.z ≃ ι) (v : Fin a.y ≃ κ) {X : Op ((τ × ι) × κ)}
    (hx : a.split = fitMatrix t u v X)
    (h : ∃ R : Channel ι (ι × κ), Close ε (marginalRecover R X) X) :
    TwoD.J.Correct a ε := by
  obtain ⟨R,hr⟩ := h
  refine ⟨refit R u (Equiv.prodCongr u v),?_⟩
  rw [hx]
  change Close ε (marginalRecover _ _) _
  rw [recover_fit]
  exact fit_close t u v hr


end TwoD.B
