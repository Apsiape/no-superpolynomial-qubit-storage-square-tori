import LaneB.ExactFlags
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}

theorem single_inside (hn : 100 ∣ n) (a : GroupIdx n) (i : Label) :
    singleLoss hn a i ⊆ (members hn a).toFinset := by
  intro x hx
  rw [singleLoss] at hx
  split at hx
  · next h =>
    rw [Finset.mem_singleton] at hx
    rw [hx,List.mem_toFinset,members,List.mem_ofFn]
    exact ⟨⟨i.val,h⟩,rfl⟩
  · exact (Finset.notMem_empty x hx).elim

theorem outside_holes (g : Mesh L n h) (b : Bool) {I F : Finset (Torus n)} (hi : F ⊆ I) :
    (holes g I)ᶜ ⊆ retained g b (holes g I) F := by
  intro x hx
  apply Finset.mem_compl.mpr
  intro h'
  rcases Finset.mem_union.mp h' with h'|h'
  · exact Finset.mem_compl.mp hx (Finset.mem_inter.mp h').2
  · obtain ⟨j,hj,hxj⟩ := Finset.mem_biUnion.mp h'
    exact Finset.mem_compl.mp hx (Finset.mem_biUnion.mpr ⟨j,hi hj,hxj⟩)

theorem outside_retained (g : Mesh L n h) (hn : 100 ∣ n) (a : GroupIdx n) (b : Bool) (i : Label) :
    (region g hn a)ᶜ ⊆ retained g b (region g hn a) (singleLoss hn a i) :=
  outside_holes g b (single_inside hn a i)

theorem retained_none (g : Mesh L n h) (hn : 100 ∣ n) (a : GroupIdx n) (b : Bool) :
    retained g b (region g hn a) (lostGroup hn a none) = (region g hn a)ᶜ := by
  change ((tape g b ∩ region g hn a) ∪ region g hn a)ᶜ = _
  rw [Finset.union_eq_right.mpr Finset.inter_subset_right]

theorem paid_eq (δ : ℝ) (i : RecIdx) : paid δ ((10000:ℝ)+1)⁻¹ i = unitLaw δ i := by
  cases i <;> rfl

set_option maxHeartbeats 900000 in
theorem flags {W : Alg e} {C : ℝ} (he : Exterior g W f C) (hn : 100 ∣ n) :
    TwoD.J.Flags g f hn := by
  intro z hz hz' a h
  obtain ⟨A,hA,h⟩ := h
  obtain ⟨hx,hs⟩ := block_source he hn a
  have hp : (Fintype.card Label:ℝ) * ((10000:ℝ)+1)⁻¹ = 1 := by norm_num [Label]
  let r (b : Bool) (i : Label) := retained g b (region g hn a) (singleLoss hn a i)
  obtain ⟨B,hB,h1,h2⟩ := make_flags hp (by positivity) hz hz' (r := r)
    (outside_retained g hn a) hx hs hA (by
      intro b i T ht
      rw [registerSum,quad_sum]
      exact h b i T ht)
  refine ⟨B,hB,?_,?_⟩
  · intro b i T ht
    have ht' : Supported e (workSide r (region g hn a) b i) T := by
      cases i with
      | none => rw [retained_none] at ht;exact ht
      | some i => exact ht
    have hh := h1 b i T ht'
    rw [registerSum,quad_sum,paid_eq] at hh
    exact hh
  · intro T ht
    have hh := h2 T ht
    simp only [totalBlock,quad_sum] at hh
    exact hh


end TwoD.B
