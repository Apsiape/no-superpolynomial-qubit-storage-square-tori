import LaneJ.Omit

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {S : Type} [Fintype S] [DecidableEq S] {a : Axes S}
variable {h r k i s j : ℕ} {e : Track} {b : Bool} {w : Removal} {x : S}
open Real
set_option maxHeartbeats 1600000

theorem sparse_edges (h r k : ℕ) : sparseTrack h r k := by
  intro e i j hd
  cases e <;> simp [diagonal,radial,transverse,edgeWidth,offset] at * <;> omega

theorem diagonal_count (h r k : ℕ) (e : Track) (I : Finset ℕ)
    (hd : ∀ i ∈ I, ∀ j ∈ I, diagonal h r k i j e) : I.card ≤ 2 := by
  rcases I.eq_empty_or_nonempty with he|hn
  · simp [he]
  let i := I.min' hn
  have hsub : I ⊆ Finset.Icc i (i+1) := by
    intro j hj
    have hl : i ≤ j := Finset.min'_le _ _ hj
    have he := sparse_edges h r k e i j (hd _ (Finset.min'_mem _ hn) _ hj)
    unfold offset at he
    rw [Finset.mem_Icc]; omega
  exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)

theorem hat_collar (hh : RangeOK h r k)
    (hc : edge h r k i b e) (ht : keepHat k i s b e) (hx : x ∈ rootBall a h r k i e s) :
    x ∈ sideCollar a r k (decide (e = .low)) ∧ (b = true → k < a.d x) := by
  rcases hh with ⟨hk,h1,h2,_⟩
  obtain ⟨hm,hx,hy⟩ := Finset.mem_filter.mp hx
  obtain ⟨hs,hu⟩ := ht
  cases e <;> cases b <;> simp [edge,smallBall,radial,edgeWidth,transverse,offset,longSide] at hc hs hx hy hu
  all_goals simp [sideCollar,slab,hm]; unfold offset; omega

theorem retained_far (hh : RangeOK h r k) (hc : edge h r k i b e)
    (ht : smallBall k (transverse k i e) s) (hf : farRoot k i b e) :
    rootBall a h r k i e s ⊆ farSide a r k b := by
  intro x hx
  rcases hh with ⟨hk,h1,h2,_⟩
  obtain ⟨hm,hx,hy⟩ := Finset.mem_filter.mp hx
  cases e <;> cases b <;> simp [farRoot,edge,smallBall,radial,edgeWidth,transverse,offset] at hc ht hx hy hf
  all_goals simp [farSide,farPatch,slab,hm]; unfold offset; omega

theorem retained_near (hh : RangeOK h r k) (hc : edge h r k i b e)
    (ht : smallBall k (transverse k i e) s) (hf : ¬farRoot k i b e) :
    b = true ∧ e = .direct ∧ 2*i < k ∧ 100*s ≤ k ∧
      rootBall a h r k i e s ⊆ nearPatch a r k := by
  have hk := hh.large
  have h₀ : b = true := by cases b <;> simp [farRoot] at *
  subst b
  have hv : e = .direct := by cases e <;> simp [edge,farRoot,transverse] at * <;> omega
  subst e
  simp [farRoot,smallBall,transverse] at ht hf
  refine ⟨rfl,rfl,hf,by omega,?_⟩
  intro x hx
  obtain ⟨hm,hx,hy⟩ := Finset.mem_filter.mp hx
  simp only [transverse,radial,offset] at hx hy
  exact Finset.mem_filter.mpr ⟨hm,by omega,by unfold offset; omega⟩

theorem trial_layout (a : Axes S) (hh : RangeOK h r k) : Layout a h r k where
  projections := sparse_edges h r k
  collars := fun _ _ _ _ hc ht =>
    ⟨fun _ hx => (hat_collar hh hc ht hx).1,fun hb _ hx => (hat_collar hh hc ht hx).2 hb⟩
  far := fun _ _ _ _ => retained_far hh
  near := fun _ _ _ _ => retained_near hh

end TwoD.J
