import LaneB.Thin
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

variable {σ τ υ ρ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    [Fintype υ] [DecidableEq υ] [Fintype ρ] [DecidableEq ρ]

def frontMore (σ : Type) [DecidableEq σ] (P : Op (τ × ι)) :=
  (liftR σ P).submatrix (Equiv.prodAssoc τ ι σ).symm (Equiv.prodAssoc τ ι σ).symm

def backMore (σ : Type) [DecidableEq σ] (W : Op (ι × κ)) :=
  (liftR σ W).submatrix (switchEnd ι κ σ).symm (switchEnd ι κ σ).symm

theorem thicken_mul (σ : Type) [Fintype σ] [DecidableEq σ] (A B : Op ((τ × ι) × κ)) :
    thicken σ (A*B) = thicken σ A * thicken σ B := by
  rw [thicken,thicken,thicken,lift_mul,Matrix.submatrix_mul_equiv]

theorem thicken_gram (σ : Type) [Fintype σ] [DecidableEq σ] (A : Op ((τ × ι) × κ)) :
    thicken σ (zGram A) = zGram (thicken σ A) := by
  rw [zGram,thicken_mul,zGram,thicken,thicken,lift_adj]
  rfl

theorem thicken_front (σ : Type) [Fintype σ] [DecidableEq σ] (P : Op (τ × ι)) :
    thicken σ (liftR κ P) = liftR κ (frontMore σ P) := by
  ext ⟨⟨i,⟨x,u⟩⟩,b⟩ ⟨⟨j,⟨y,v⟩⟩,c⟩
  change P (i,x) (j,y) * (1 : Op κ) b c * (1 : Op σ) u v =
    P (i,x) (j,y) * (1 : Op σ) u v * (1 : Op κ) b c
  ring

theorem thicken_back (σ : Type) [Fintype σ] [DecidableEq σ] (W : Op (ι × κ)) :
    thicken σ (surround τ W) = surround τ (backMore σ W) := by
  ext ⟨⟨i,⟨x,u⟩⟩,b⟩ ⟨⟨j,⟨y,v⟩⟩,c⟩
  change (1 : Op τ) i j * W (x,b) (y,c) * (1 : Op σ) u v =
    (1 : Op τ) i j * (W (x,b) (y,c) * (1 : Op σ) u v)
  rw [mul_assoc]

theorem front_external (σ : Type) [Fintype σ] [DecidableEq σ] (X : Op ι) :
    frontMore σ (external τ X) = external τ (liftR σ X) := by
  ext ⟨i,x,u⟩ ⟨j,y,v⟩
  change (1 : Op τ) i j * X x y * (1 : Op σ) u v =
    (1 : Op τ) i j * (X x y * (1 : Op σ) u v)
  rw [mul_assoc]

def moveFront (u : ι ≃ υ) (P : Op (τ × ι)) :=
  P.submatrix (Equiv.prodCongr (Equiv.refl τ) u.symm) (Equiv.prodCongr (Equiv.refl τ) u.symm)

def moveBack (u : ι ≃ υ) (W : Op (ι × κ)) :=
  W.submatrix (Equiv.prodCongr u.symm (Equiv.refl κ)) (Equiv.prodCongr u.symm (Equiv.refl κ))

theorem fit_mul (u : ι ≃ υ) (A B : Op ((τ × υ) × κ)) :
    fitMatrix (Equiv.refl _) u (Equiv.refl _) (A*B) =
      fitMatrix (Equiv.refl _) u (Equiv.refl _) A * fitMatrix (Equiv.refl _) u (Equiv.refl _) B := by
  unfold fitMatrix
  rw [Matrix.submatrix_mul_equiv]

theorem fit_gram (u : ι ≃ υ) (A : Op ((τ × υ) × κ)) :
    fitMatrix (Equiv.refl _) u (Equiv.refl _) (zGram A) =
      zGram (fitMatrix (Equiv.refl _) u (Equiv.refl _) A) := by rw [zGram,fit_mul]; rfl

theorem fit_front (u : ι ≃ υ) (P : Op (τ × ι)) :
    fitMatrix (Equiv.refl _) u (Equiv.refl _) (liftR κ (moveFront u P)) = liftR κ P := by
  ext ⟨⟨i,x⟩,b⟩ ⟨⟨j,y⟩,c⟩
  change P (i,u.symm (u x)) (j,u.symm (u y)) * (1 : Op κ) b c = P (i,x) (j,y) * (1 : Op κ) b c
  simp

theorem fit_back (u : ι ≃ υ) (W : Op (ι × κ)) :
    fitMatrix (Equiv.refl _) u (Equiv.refl _) (surround τ (moveBack u W)) = surround τ W := by
  ext ⟨⟨i,x⟩,b⟩ ⟨⟨j,y⟩,c⟩
  change (1 : Op τ) i j * W (u.symm (u x),b) (u.symm (u y),c) = (1 : Op τ) i j * W (x,b) (y,c)
  simp

theorem fit_leg (u : ι ≃ υ) (M : Op υ) :
    fitMatrix (Equiv.refl _) u (Equiv.refl _) (liftR κ (external τ M)) =
      liftR κ (external τ (M.submatrix u u)) := rfl


end TwoD.B
