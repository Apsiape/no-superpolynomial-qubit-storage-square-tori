import LaneB.Moments
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
attribute [local irreducible] TwoD.J.members
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}

variable {δ : ℝ} {A : Table e n}

theorem sum_trace_real {I : Type} [Fintype I] (X : I → Op ι) (T : Op ι) :
    ∑ i, (trace (X i * T)).re = (trace ((∑ i, X i)*T)).re := by
  simp [Matrix.sum_mul,trace_sum]

theorem prior_sum (δ : ℝ) (X : Op ι) :
    (∑ i, ∑ j, (unitLaw δ i * unitLaw δ j) • X) = X := by
  simp_rw [← Finset.sum_smul,← Finset.mul_sum,unit_sum_law,mul_one]
  rw [unit_sum_law,one_smul]

theorem two_labels (hr : Realized g f hn δ A) (p : Finset (GroupIdx n))
    (j : JointIdx n) (a : GroupIdx n) (T : JointIdx n → Alg (doubled e)) (ht : insensitive a T)
    (x y : RecIdx) :
    quad ((putDisplay g f hn δ A).state p (pairUpdate a j x y)) (T (pairUpdate a j x y)) =
      (trace ((if a ∈ p then A a x y else (unitLaw δ x * unitLaw δ y) •
        padded false ∅ (sourceBlock f hn a)) * readTest (adjacent f hn δ A p j a)
          (drawn e false ∅ f.K) (T j))).re := by
  have ht' : T (pairUpdate a j x y) = T j := ht _ _ (by
    intro b i hi
    cases b <;> simp [pairUpdate,readSide,hi])
  have hf : adjacent f hn δ A p (pairUpdate a j x y) a = adjacent f hn δ A p j a :=
    adjacent_ext (fun _ _ => Iff.rfl) (by intro i hi; simp [pairUpdate,hi])
  change quad (displayState f hn δ A p _) _ = _
  rw [display_split hr p _ a,ht',hf,test_value]
  simp only [outputCell,pairUpdate,Function.update_self]

theorem replace_outside_step (hr : Realized g f hn δ A) {p : Finset (GroupIdx n)}
    {a : GroupIdx n} (ha : a ∉ p) (T : JointIdx n → Alg (doubled e)) (ht : insensitive a T)
    (hs : ∀ j, Supported (doubled e) (layers (region g hn a))ᶜ (T j)) :
    ∑ j, quad ((putDisplay g f hn δ A).state p j) (T j) =
    ∑ j, quad ((putDisplay g f hn δ A).state (insert a p) j) (T j) := by
  apply sum_pairs a
  intro j
  have hf : adjacent f hn δ A (insert a p) j a = adjacent f hn δ A p j a :=
    adjacent_ext (by intro i hi; simp [hi]) (fun i _ => ⟨rfl,rfl⟩)
  have he := outside_moment hr a (readTest_support (adjacent_support hr p j a)
    (frame_external hr a) (hs j))
  simp only [two_labels hr _ j a T ht,ite_eq_right ha,ite_eq_left (Finset.mem_insert_self _ _),hf]
  simp_rw [sum_trace_real]
  rw [prior_sum]
  exact congrArg Complex.re he.symm


end TwoD.B
