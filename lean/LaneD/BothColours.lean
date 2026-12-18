import LaneD.ExteriorState
import LaneB.InsideStep
import LaneB.Initial
import LaneJ.Stages
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

open TwoD.J
attribute [local irreducible] TwoD.J.members
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}
variable {δ : ℝ} {A : Table e n}

/-- Keep both colours of the outside while tracing the unused interior. -/
def retainedAll (g : Mesh L n h) (b : Bool) (l : Finset (Torus n)) :=
  survives g b l ∪ (interiors g)ᶜ

theorem retained_access (g : Mesh L n h) (hn : 100 ∣ n) (p : Finset (GroupIdx n)) (a : GroupIdx n)
    (b : Bool) (r : RecordVec n) :
    chosen b (moved g hn (insert a p)) (retainedAll g b (patternAt hn (insert a p) r)) ⊆
      access (region g hn a) (retained g b (region g hn a) (lostGroup hn a (r a))) b := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  rcases Finset.mem_union.mp hy with hy|hy
  · exact side_avail g hn p a b r (Finset.mem_image.mpr ⟨_,hy,rfl⟩)
  · exact Finset.mem_union_left _ (Finset.mem_compl.mpr fun hm =>
      Finset.mem_compl.mp hy (region_all g hn a (Finset.mem_filter.mp hm).2))

theorem retained_moment (hr : Realized g f hn δ A) {p : Finset (GroupIdx n)}
    {a : GroupIdx n} (ha : a ∉ p) (b : Bool) (r : RecordVec n)
    {Z : Alg e} (hz : Supported e (retainedAll g b (patternAt hn (insert a p) r)) Z)
    {F K : Alg (doubled e)} (hf : Supported (doubled e) (layers (region g hn a))ᶜ F)
    (hk : Supported (doubled e) (layers (region g hn a))ᶜ K) :
    trace (registerSum b (A a) (r a) * readTest F K (drawn e b (moved g hn (insert a p)) Z)) =
    trace ((unitLaw δ (r a) • padded false ∅ (sourceBlock f hn a)) *
      readTest F K (drawn e b (moved g hn p) Z)) := by
  obtain ⟨_,_,he⟩ := hr.exterior
  have hmono : (layers (region g hn a))ᶜ ⊆
      access (region g hn a) (retained g b (region g hn a) (lostGroup hn a (r a))) b :=
    Finset.subset_union_left
  have hF := supported_mono hmono hf
  have hK := supported_mono hmono hk
  have hz' := supported_mono (retained_access g hn p a b r) (drawn_support hz b (moved g hn (insert a p)))
  rw [side_moment hr a b (r a) (readTest_support hF hK hz'),move_region,
    ← reroute_drawn (move_separate he hn ha),swap_moment hf hk,pad_real]

theorem retained_step (hr : Realized g f hn δ A) {p : Finset (GroupIdx n)}
    {a : GroupIdx n} (ha : a ∉ p) (b : Bool) (r : RecordVec n) (Z : Alg e)
    (hz : Supported e (retainedAll g b (patternAt hn (insert a p) r)) Z) :
    selected (putDisplay g f hn δ A) (insert a p) b r Z =
    selected (putDisplay g f hn δ A) p b r Z := by
  unfold selected
  apply sum_by_label a
  intro t
  have hf : adjacent f hn δ A (insert a p) (pairIdx b r t) a =
      adjacent f hn δ A p (pairIdx b r t) a :=
    adjacent_ext (by intro i hi; simp [hi]) (fun i _ => ⟨rfl,rfl⟩)
  have he := retained_moment hr ha b r hz (adjacent_support hr p (pairIdx b r t) a)
    (frame_external hr a)
  simp only [one_label hr _ a b r t Z,ite_eq_right ha,ite_eq_left (Finset.mem_insert_self _ _),hf]
  rw [sum_trace_real,sum_trace_real,← Finset.sum_smul,← Finset.mul_sum,unit_sum_law,mul_one]
  exact congrArg Complex.re he


theorem retained_quad (hr : Realized g f hn δ A) (p : Finset (GroupIdx n)) (b : Bool)
    (r : RecordVec n) (Z : Alg e) (hz : Supported e (retainedAll g b (patternAt hn p r)) Z) :
    selected (putDisplay g f hn δ A) p b r Z = law δ r * quad f.ω Z := by
  induction p using Finset.induction_on with
  | empty => exact (initial_display hr).test b r Z
  | @insert a p ha ih =>
    exact (retained_step hr ha b r Z hz).trans (ih (supported_mono
      (Finset.union_subset_union (wider ..) (Finset.Subset.refl _)) hz))

end TwoD.D
