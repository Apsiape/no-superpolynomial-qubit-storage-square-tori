import LaneJ.Kadison
import LaneJ.Inputs

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

/- Partial trace and reference channel algebra copied from accepted
   lane B checkpoint 7, Columns, ColumnChannel, Register and Protected. -/
variable {τ : Type} [Fintype τ] [DecidableEq τ]

def colFamily (X : Op (ι × κ)) (a : κ) := Matrix.of fun i j => X i (j,a)

theorem column_pull (X A : Op (ι × κ)) :
    trOut (Xᴴ * A * X) = pull (colFamily X) A := by
  ext i j
  simp only [trOut,of_apply,pull,Matrix.sum_apply,Matrix.mul_apply,colFamily,conjTranspose_apply]

def basisInsert (ι : Type) [DecidableEq ι] (a : κ) : Matrix (ι × κ) ι ℂ :=
  Matrix.of fun i j => if i = (j,a) then 1 else 0

theorem insert_columns (X : Op (ι × κ)) (a : κ) : X * basisInsert ι a = colFamily X a := by
  ext i j
  simp [Matrix.mul_apply,basisInsert,colFamily]

theorem trOut_mono {X Y : Op (ι × κ)} (h : X ≤ Y) : trOut X ≤ trOut Y := by
  have he (Z : Op (ι × κ)) : trOut Z = pull (basisInsert (κ := κ) ι) Z := by
    have h := column_pull (1 : Op (ι × κ)) Z
    have hi : colFamily (1 : Op (ι × κ)) = basisInsert ι := by
      funext a
      rw [← insert_columns,Matrix.one_mul]
    simpa only [hi,conjTranspose_one,one_mul,mul_one] using h
  rw [he,he]
  exact pull_mono _ h

theorem trOut_pos {X : Op (ι × κ)} (h : 0 ≤ X) : 0 ≤ trOut X := by
  have he : trOut (0 : Op (ι × κ)) = 0 := by ext; simp [trOut]
  exact he.ge.trans (trOut_mono h)

theorem trOut_smul (r : ℝ) (X : Op (ι × κ)) :
    trOut (r • X) = r • trOut X := by
  ext i j
  simp [trOut,Finset.smul_sum]

theorem close_trOut {a : ℝ} {X Y : Op (ι × κ)} (h : Close a X Y) :
    Close a (trOut X) (trOut Y) := by
  simp only [Close,psd_iff] at *
  simpa only [trOut_smul] using And.intro (trOut_mono h.1) (trOut_mono h.2)

def rightAct (E : Channel ι κ) (X : Op (τ × ι)) : Op (τ × κ) :=
  Matrix.of fun i j => E.act (subBlock X i.1 j.1) i.2 j.2

theorem subBlock_mul (X : Op (τ × ι)) (K : Matrix κ ι ℂ) (a b : τ) :
    subBlock (((1:Op τ) ⊗ₖ K)*X*((1:Op τ) ⊗ₖ K)ᴴ) a b = K * subBlock X a b * Kᴴ := by
  ext i j
  simp [subBlock,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,apply_ite]

theorem rightAct_push (E : Channel ι κ) (X : Op (τ × ι)) :
    rightAct E X = pushState (fun k => (1:Op τ) ⊗ₖ E.K k) X := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp only [rightAct,of_apply,Channel.act,pushState,Matrix.sum_apply,← subBlock_mul]
  rfl

theorem rightAct_mono (E : Channel ι κ) {X Y : Op (τ × ι)} (h : X ≤ Y) :
    rightAct E X ≤ rightAct E Y := by
  rw [rightAct_push,rightAct_push]
  exact push_mono _ h

theorem rightAct_pos (E : Channel ι κ) {X : Op (τ × ι)} (h : 0 ≤ X) :
    0 ≤ rightAct E X := by rw [rightAct_push]; exact push_pos _ h

theorem rightAct_smul (E : Channel ι κ) (X : Op (τ × ι)) (r : ℝ) :
    rightAct E (r • X) = r • rightAct E X := by
  rw [rightAct_push,rightAct_push]
  simp only [pushState,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]

def unassoc (X : Op (τ × (ι × κ))) : Op ((τ × ι) × κ) :=
  X.submatrix (fun i => (i.1.1,(i.1.2,i.2))) (fun i => (i.1.1,(i.1.2,i.2)))


variable {j z y : ℕ} {A B : Op (JointSpace j z y)}

theorem enter_mono (R : Repair z y) (h : A ≤ B) :
    withEntrance R A ≤ withEntrance R B := by
  have he := rightAct_mono R (trOut_mono h)
  change unassoc (rightAct R (trOut A)) ≤ unassoc (rightAct R (trOut B))
  rw [Matrix.le_iff] at *
  exact he.submatrix _

theorem enter_scale (R : Repair z y) (a : ℝ) (X : Op (JointSpace j z y)) :
    withEntrance R (a • X) = a • withEntrance R X := by
  change unassoc (rightAct R (trOut (a • X))) = _
  rw [trOut_smul,rightAct_smul]
  rfl

end TwoD.J
