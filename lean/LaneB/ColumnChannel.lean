import LaneB.BandRecovery
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {τ : Type} [Fintype τ]

def asChannel (V : τ → Matrix κ ι ℂ) (ht : pull V 1 = 1) : Channel ι κ where
  count := Fintype.card τ
  K := fun j => V ((Fintype.equivFin τ).symm j)
  tp := by
    rw [pull_one] at ht
    exact (Equiv.sum_comp (Fintype.equivFin τ).symm (fun j => (V j)ᴴ * V j)).trans ht

theorem asChannel_act (V : τ → Matrix κ ι ℂ) (ht : pull V 1 = 1) (X : Op ι) :
    (asChannel V ht).act X = pushState V X :=
  Equiv.sum_comp (Fintype.equivFin τ).symm (fun j => V j * X * (V j)ᴴ)

def basisInsert (ι : Type) [DecidableEq ι] (a : κ) : Matrix (ι × κ) ι ℂ :=
  Matrix.of fun i j => if i = (j,a) then 1 else 0

theorem insert_columns (X : Op (ι × κ)) (a : κ) : X * basisInsert ι a = colFamily X a := by
  ext i j
  simp [Matrix.mul_apply,basisInsert,colFamily]

theorem lifted_push (X : Op ι) : pushState (basisInsert (κ := κ) ι) X = liftR κ X := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [liftR,pushState,Matrix.sum_apply,Matrix.mul_apply,basisInsert,Matrix.one_apply,ite_and]
  split <;> simp_all [eq_comm]

theorem column_push (X : Op (ι × κ)) (A : Op ι) :
    pushState (colFamily X) A = amp X (liftR κ A) := by
  rw [amp,← lifted_push]
  simp only [pushState,Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← insert_columns,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem column_channel {X : Op (ι × κ)} (h : trOut (Xᴴ*X) = 1) :
    ∃ R : Channel ι (ι × κ), ∀ A, R.act A = amp X (liftR κ A) := by
  have ht : pull (colFamily X) 1 = 1 := by rw [← column_pull,mul_one,h]
  exact ⟨asChannel _ ht,fun A => (asChannel_act _ _ A).trans (column_push X A)⟩

theorem column_change (X : Op (ι × κ)) (M : Op ι) :
    trOut ((X * liftR κ M)ᴴ * (X * liftR κ M)) = Mᴴ * trOut (Xᴴ*X) * M := by
  rw [conjTranspose_mul,← lift_adj,mul_assoc,← mul_assoc Xᴴ,liftR,liftR,
    trOut_left,trOut_right,mul_assoc]

theorem amp_mul (A B X : Op ι) : amp (A*B) X = amp A (amp B X) := by
  simp only [amp,conjTranspose_mul,mul_assoc]

theorem lift_amp (A X : Op ι) : liftR κ (amp A X) = amp (liftR κ A) (liftR κ X) := by
  rw [amp,lift_mul,lift_mul,lift_adj,amp]


end TwoD.B
