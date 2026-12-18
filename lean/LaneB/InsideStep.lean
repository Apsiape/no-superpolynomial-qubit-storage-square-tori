import LaneB.OutsideStep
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

theorem one_label (hr : Realized g f hn δ A) (p : Finset (GroupIdx n)) (a : GroupIdx n)
    (b : Bool) (r t : RecordVec n) (Z : Alg e) (x : RecIdx) :
    quad ((putDisplay g f hn δ A).state p (pairIdx b r (Function.update t a x)))
      ((putDisplay g f hn δ A).put b p Z) =
      (trace ((if a ∈ p then entryFor b (A a) (r a) x else
        (unitLaw δ (r a) * unitLaw δ x) • padded false ∅ (sourceBlock f hn a)) *
        readTest (adjacent f hn δ A p (pairIdx b r t) a) (drawn e false ∅ f.K)
          (drawn e b (moved g hn p) Z))).re := by
  have hf : adjacent f hn δ A p (pairIdx b r (Function.update t a x)) a =
      adjacent f hn δ A p (pairIdx b r t) a :=
    adjacent_ext (fun _ _ => Iff.rfl) (by intro i hi; cases b <;> simp [pairIdx,hi])
  change quad (displayState f hn δ A p _) (drawn e b (moved g hn p) Z) = _
  rw [display_split hr p _ a,hf,test_value]
  cases b <;> simp [outputCell,pairIdx,entryFor,mul_comm (unitLaw δ x) (unitLaw δ (r a))]

theorem inside_step (hr : Realized g f hn δ A) {p : Finset (GroupIdx n)}
    {a : GroupIdx n} (ha : a ∉ p) (b : Bool) (r : RecordVec n) (Z : Alg e)
    (hz : Supported e (survives g b (patternAt hn (insert a p) r)) Z) :
    selected (putDisplay g f hn δ A) (insert a p) b r Z =
    selected (putDisplay g f hn δ A) p b r Z := by
  unfold selected
  apply sum_by_label a
  intro t
  have hf : adjacent f hn δ A (insert a p) (pairIdx b r t) a =
      adjacent f hn δ A p (pairIdx b r t) a :=
    adjacent_ext (by intro i hi; simp [hi]) (fun i _ => ⟨rfl,rfl⟩)
  have he := active_moment hr ha b r hz (adjacent_support hr p (pairIdx b r t) a)
    (frame_external hr a)
  simp only [one_label hr _ a b r t Z,ite_eq_right ha,ite_eq_left (Finset.mem_insert_self _ _),hf]
  rw [sum_trace_real,sum_trace_real,← Finset.sum_smul,← Finset.mul_sum,unit_sum_law,mul_one]
  exact congrArg Complex.re he


end TwoD.B
