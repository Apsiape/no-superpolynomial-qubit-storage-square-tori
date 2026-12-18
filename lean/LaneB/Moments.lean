import LaneB.Adjacent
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

theorem pad_real (b : Bool) (s : Finset (Torus L)) (c : ℝ) (T : Alg e) :
    padded b s (c • T) = c • padded b s T := by
  rw [padded,padded,smul_comm]
  congr 1
  ext i j
  simp only [drawn,of_apply,Matrix.smul_apply]
  split
  · rfl
  · exact (smul_zero c).symm

theorem outside_moment (hr : Realized g f hn δ A) (a : GroupIdx n)
    {Y : Alg (doubled e)} (hy : Supported (doubled e) (layers (region g hn a))ᶜ Y) :
    trace (totalBlock (A a) * Y) = trace (padded false ∅ (sourceBlock f hn a) * Y) := by
  obtain ⟨_,_,he⟩ := hr.exterior
  obtain ⟨hp,hs⟩ := total_pos_support (hr.blocks a).1
  obtain ⟨hq,ht⟩ := block_source he hn a
  rw [padded_false (region g hn a)]
  refine trace_drawn (outside_access (block_shape he hn a)) hp.isHermitian hq.isHermitian
    hs (ht _) ?_ hy
  intro T hT
  rw [drawn_fixed hT]
  simp only [totalBlock,quad_sum]
  exact (hr.blocks a).2.2 T hT

theorem side_moment (hr : Realized g f hn δ A) (a : GroupIdx n) (b : Bool) (i : RecIdx)
    {Y : Alg (doubled e)}
    (hy : Supported (doubled e)
      (access (region g hn a) (retained g b (region g hn a) (lostGroup hn a i)) b) Y) :
    trace (registerSum b (A a) i * Y) =
      trace (padded b (region g hn a) (unitLaw δ i • sourceBlock f hn a) * Y) := by
  obtain ⟨_,_,he⟩ := hr.exterior
  obtain ⟨hp,hs⟩ := row_pos_support (hr.blocks a).1 b i
  obtain ⟨hq,ht⟩ := block_source he hn a
  have hv := side_access (b := b) (block_shape he hn a)
    (outside_holes g b (all_losses (hn := hn) (a := a) i))
  have hr' := hq.smul (unit_nonneg hr.nonneg hr.upper i)
  refine trace_drawn hv hp.isHermitian hr'.isHermitian hs (by rw [pad_real]; exact supported_scale (ht b) _) ?_ hy
  intro T hT
  rw [registerSum,quad_sum,quad_scale]
  exact (hr.blocks a).2.1 b i T hT

theorem active_moment (hr : Realized g f hn δ A) {p : Finset (GroupIdx n)}
    {a : GroupIdx n} (ha : a ∉ p) (b : Bool) (r : RecordVec n)
    {Z : Alg e} (hz : Supported e (survives g b (patternAt hn (insert a p) r)) Z)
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
  have hz' := supported_mono (side_avail g hn p a b r) (drawn_support hz b (moved g hn (insert a p)))
  rw [side_moment hr a b (r a) (readTest_support hF hK hz'),move_region,
    ← reroute_drawn (move_separate he hn ha),swap_moment hf hk,pad_real]


end TwoD.B
