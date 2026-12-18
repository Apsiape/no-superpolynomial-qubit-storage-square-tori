import LaneB.FlagSlack
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}

variable {I : Type} [Fintype I]

def bothFlag (z : ℝ) (A : I → I → Op ι) (V : Bool → I → Op ι) (D : Op ι) :
    Option I → Option I → Op ι
  | some i, some j => flagQ z • A i j
  | some i, none => V false i
  | none, some j => V true j
  | none, none => D

def entryFor (b : Bool) (A : I → I → Op ι) (i j : I) := if b then A j i else A i j

def registerSum (b : Bool) (A : I → I → Op ι) (i : I) := ∑ j, entryFor b A i j
def totalBlock (A : I → I → Op ι) := ∑ i, ∑ j, A i j

theorem rows_total (b : Bool) (A : I → I → Op ι) :
    ∑ i, registerSum b A i = totalBlock A := by
  cases b
  · rfl
  · exact Finset.sum_comm

theorem some_row (z : ℝ) (A : I → I → Op ι) (V : Bool → I → Op ι) (D : Op ι)
    (b : Bool) (i : I) :
    registerSum b (bothFlag z A V D) (some i) = V b i + flagQ z • registerSum b A i := by
  rw [registerSum,Fintype.sum_option,registerSum,Finset.smul_sum]
  cases b <;> rfl

theorem none_row (z : ℝ) (A : I → I → Op ι) (V : Bool → I → Op ι) (D : Op ι)
    (b : Bool) : registerSum b (bothFlag z A V D) none = D + ∑ j, V (!b) j := by
  rw [registerSum,Fintype.sum_option]
  cases b <;> rfl

theorem flag_pos_support {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1/8)
    {A : I → I → Alg d} {V : Bool → I → Alg d} {D : Alg d} {s : Finset S}
    (hA : ∀ i j, (A i j).PosSemidef ∧ Supported d s (A i j))
    (hV : ∀ b i, (V b i).PosSemidef ∧ Supported d s (V b i))
    (hD : D.PosSemidef ∧ Supported d s D) :
    ∀ i j, (bothFlag z A V D i j).PosSemidef ∧ Supported d s (bothFlag z A V D i j) := by
  rintro (_|i) (_|j)
  · exact hD
  · exact hV true _
  · exact hV false _
  · exact ⟨(hA _ _).1.smul (flag_nonneg hz hz'),supported_scale (hA _ _).2 _⟩

theorem row_pos_support {A : I → I → Alg d} {s : Finset S}
    (hA : ∀ i j, (A i j).PosSemidef ∧ Supported d s (A i j)) (b : Bool) (i : I) :
    (registerSum b A i).PosSemidef ∧ Supported d s (registerSum b A i) := by
  have h (j : I) : (entryFor b A i j).PosSemidef ∧ Supported d s (entryFor b A i j) := by
    cases b <;> exact hA _ _
  exact ⟨(Finset.sum_nonneg fun j _ => (h j).1.nonneg).posSemidef,
    supported_sum _ fun j _ => (h j).2⟩

theorem total_pos_support {A : I → I → Alg d} {s : Finset S}
    (hA : ∀ i j, (A i j).PosSemidef ∧ Supported d s (A i j)) :
    (totalBlock A).PosSemidef ∧ Supported d s (totalBlock A) :=
  ⟨(Finset.sum_nonneg fun i _ => (row_pos_support hA false i).1.nonneg).posSemidef,
    supported_sum _ fun i _ => (row_pos_support hA false i).2⟩

theorem rel_sum {f : I → ℝ} {x z p : ℝ} (hp : (Fintype.card I : ℝ)*p = 1)
    (h : ∀ i, boundedRel z (f i) (p*x)) : boundedRel z (∑ i, f i) x := by
  have h1 := Finset.sum_le_sum (s := Finset.univ) fun i _ => (h i).1
  have h2 := Finset.sum_le_sum (s := Finset.univ) fun i _ => (h i).2
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h1 h2
  constructor <;> nlinarith [congrArg (fun y => y*((1-z)*x)) hp,congrArg (fun y => y*((1+z)*x)) hp]


end TwoD.B
