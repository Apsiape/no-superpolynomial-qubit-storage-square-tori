import LaneD.Branches
import LaneD.Finish
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {k N : ℕ} {δ ε T a v : ℝ}
variable {τ υ : Type} [Fintype τ] [DecidableEq τ] [Fintype υ] [DecidableEq υ]

def pack (k : ℕ) : (Bit × Outputs k) ≃ Outputs (k+1) where
  toFun p := (Fin.cons p.1 p.2.1,p.2.2)
  invFun x := (x.1 0,(fun i => x.1 i.succ,x.2))
  left_inv := by
    rintro ⟨a,b,c⟩
    simp
  right_inv := by
    rintro ⟨x,c⟩
    refine Prod.ext (funext ?_) rfl
    intro i
    cases i using Fin.cases <;> simp

def stack (ι : Type) (k : ℕ) : ((ι × Bit) × Outputs k) ≃ (ι × Outputs (k+1)) :=
  (Equiv.prodAssoc ι Bit (Outputs k)).trans ((Equiv.refl ι).prodCongr (pack k))

def emptyReg : Outputs 0 ≃ Bit where
  toFun p := p.2
  invFun b := (fun i => Fin.elim0 i,b)
  left_inv := fun _ => Prod.ext (Subsingleton.elim _ _) rfl
  right_inv := fun _ => rfl

def monitor (j : Fin (k+1)) := inBasis (pack k) (bellEffect j)

theorem monitor_entry (j : Fin (k+1)) (a b : Bit) (x y : Outputs k) :
    monitor j (a,x) (b,y) =
      if ∀ i, i ≠ j → (Fin.cons a x.1 : Fin (k+1) → Bit) i = (Fin.cons b y.1 : Fin (k+1) → Bit) i then
        bell ((Fin.cons a x.1 : Fin (k+1) → Bit) j,x.2) ((Fin.cons b y.1 : Fin (k+1) → Bit) j,y.2) else 0 :=
  effect_entry j (pack k (a,x)) (pack k (b,y))

theorem monitor_first (a b : Bit) (x y : Outputs k) :
    monitor 0 (a,x) (b,y) = if x.1 = y.1 then bell (a,x.2) (b,y.2) else 0 := by
  rw [monitor_entry]
  simp [Fin.forall_fin_succ,funext_iff]

theorem monitor_empty :
    monitor (k := 0) 0 = inBasis ((Equiv.refl Bit).prodCongr emptyReg) bell := by
  ext ⟨a,x⟩ ⟨b,y⟩
  rw [monitor_first,ite_eq_left (Subsingleton.elim _ _)]
  rfl

theorem monitor_live :
    inBasis (stack Bit k) (monitor (k := k+1) 0) = readLeg false (monitor (k := k) 0) := by
  ext ⟨⟨a,b⟩,x⟩ ⟨⟨c,d⟩,y⟩
  change monitor 0 (a,pack k (b,x)) (c,pack k (d,y)) =
    monitor 0 (a,x) (c,y) * (1 : Op Bit) b d
  simp [monitor_first,pack,funext_iff,Fin.forall_fin_succ,Matrix.one_apply]
  split_ifs <;> simp_all

theorem monitor_saved (j : Fin (k+1)) :
    inBasis (stack Bit k) (monitor j.succ) = readLeg true (monitor j) := by
  ext ⟨⟨a,b⟩,x⟩ ⟨⟨c,d⟩,y⟩
  change monitor j.succ (a,pack k (b,x)) (c,pack k (d,y)) =
    (1 : Op Bit) a c * monitor j (b,x) (d,y)
  rw [monitor_entry,monitor_entry]
  simp [pack,Matrix.one_apply,Fin.forall_fin_succ]
  by_cases h : a = c <;> simp [h,Ne.symm (Fin.succ_ne_zero j)]

end TwoD.D
