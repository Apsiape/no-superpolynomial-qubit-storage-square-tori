import LaneB.Register
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {τ υ ρ μ : Type} [Fintype τ] [DecidableEq τ] [Fintype υ] [DecidableEq υ]
  [Fintype ρ] [DecidableEq ρ] [Fintype μ] [DecidableEq μ]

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

theorem rightAct_out (E : Channel ι κ) (X : Op (τ × ι)) :
    trOut (rightAct E X) = trOut X := by
  ext i j
  exact channel_tp E (subBlock X i j)

theorem channel_sum (E : Channel ι κ) (f : τ → Op ι) :
    (∑ i, E.act (f i)) = E.act (∑ i, f i) := by
  simp only [Channel.act,Matrix.mul_sum,Matrix.sum_mul]
  rw [Finset.sum_comm]

theorem rightAct_first (E : Channel ι κ) (X : Op (τ × ι)) :
    trFirst (rightAct E X) = E.act (trFirst X) := by
  have he : trFirst X = ∑ a, subBlock X a a := by
    ext i j
    simp [trFirst,subBlock,Matrix.sum_apply]
  rw [he,← channel_sum]
  ext i j
  rw [Matrix.sum_apply]
  rfl

def unassoc (X : Op (τ × (ι × κ))) : Op ((τ × ι) × κ) :=
  X.submatrix (fun i => (i.1.1,(i.1.2,i.2))) (fun i => (i.1.1,(i.1.2,i.2)))

theorem unassoc_reassoc (X : Op ((τ × ι) × κ)) : unassoc (reassoc X) = X := rfl

def operate (E : Channel ι κ) (X : Op (τ × (υ × ι))) : Op (τ × (υ × κ)) :=
  reassoc (rightAct E (unassoc X))

theorem operate_pos (E : Channel ι κ) {X : Op (τ × (υ × ι))} (h : 0 ≤ X) :
    0 ≤ operate E X := by
  have h1 : 0 ≤ unassoc X := (h.posSemidef.submatrix _).nonneg
  exact ((rightAct_pos E h1).posSemidef.submatrix _).nonneg

theorem exact_protection (E : Channel ι κ) (X : Op (τ × (υ × ι))) :
    trOut (unassoc (operate E X)) = trOut (unassoc X) :=
  rightAct_out _ _

theorem operated_marginal (E : Channel ι κ) (X : Op (τ × (υ × ι))) :
    trFirst (operate E X) = rightAct E (trFirst X) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  rw [trFirst,of_apply]
  change (∑ u : τ, E.act (subBlock (unassoc X) (u,a) (u,b)) i j) = _
  rw [← Matrix.sum_apply,channel_sum]
  have he : (∑ u, subBlock (unassoc X) (u,a) (u,b)) = subBlock (trFirst X) a b := by
    ext c l
    simp [subBlock,trFirst,unassoc,Matrix.sum_apply]
  rw [he]
  rfl

def keepOld (X : Op (τ × ((υ × ι) × (κ × ρ)))) : Op ((τ × ρ) × (υ × ι)) :=
  trOut (X.submatrix (fun i : ((τ × ρ) × (υ × ι)) × κ => (i.1.1.1,(i.1.2,(i.2,i.1.1.2))))
    (fun i => (i.1.1.1,(i.1.2,(i.2,i.1.1.2)))))

theorem keepOld_pos {X : Op (τ × ((υ × ι) × (κ × ρ)))} (h : 0 ≤ X) :
    0 ≤ keepOld X := trOut_pos (h.posSemidef.submatrix _).nonneg

theorem keepOld_first (X : Op (τ × ((υ × ι) × (κ × ρ)))) :
    trFirst (keepOld X) = trOut (trFirst X) := by
  ext ⟨u,i⟩ ⟨v,j⟩
  simp only [keepOld,trOut,trFirst,of_apply,submatrix_apply,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]


end TwoD.B
