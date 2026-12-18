import LaneD.BarFilter
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.B TwoD.X
open TwoD.J (Mesh vertex volume)
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {F : Interaction e}
variable {d₀ z : ℕ} {r J β C q y : ℝ}

def keepMask (F : Interaction d) (P : Finset S) (p : Finset S → Prop) (j : Fin F.count) :=
  decide (p (F.supp j) ∨ ¬X.meets P (F.supp j))

def outBase (F : Interaction d) (P : Finset S) :=
  X.part F fun j => ¬X.meets P (F.supp j)

theorem out_base_local (F : Interaction d) (P : Finset S) :
    Supported d Pᶜ (outBase F P) :=
  part_local F fun _ h _ hx => Finset.mem_compl.mpr fun hy => h ⟨_,hx,hy⟩

theorem stays_meets {P a : Finset S} (ha : confinedTerm P a) : X.meets P a := by
  obtain ⟨⟨x,hx⟩,he⟩ := ha
  exact ⟨x,hx,he hx⟩

theorem mask_parts (F : Interaction d) (β : ℝ) (P : Finset S) {p : Finset S → Prop}
    (hp : ∀ a, p a → confinedTerm P a) :
    cutBase β F (keepMask F P p) =
      X.part (scaled F β) (fun j => p (F.supp j)) + outBase (scaled F β) P := by
  rw [cut_packet,packet,outBase,X.part,X.part,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : p (F.supp j)
  · simp [scaled,keepMask,h,stays_meets (hp _ h),factorAt]
  · by_cases he : X.meets P (F.supp j) <;> simp [scaled,keepMask,h,he,factorAt]

theorem mask_divides (F : Interaction d) (P : Finset S) {p : Finset S → Prop}
    (hp : ∀ a, p a → confinedTerm P a) :
    Divides (prune F (keepMask F P p)) P := by
  intro j hj
  change factorAt (keepMask F P p j) • F.term j ≠ 0 at hj
  by_cases he : X.meets P (F.supp j)
  · left
    by_cases h : p (F.supp j)
    · exact (hp _ h).2
    simp [keepMask,he,h,factorAt] at hj
  · exact Or.inr fun _ hx => Finset.mem_compl.mpr fun hy => he ⟨_,hx,hy⟩

theorem energy_out (F : Interaction d) (P : Finset S) :
    energy F - X.wall F P = insideH F P + outBase F P := by
  unfold energy X.wall insideH outBase X.part
  rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : X.meets P (F.supp i)
  · obtain ⟨x,hx,_⟩ := id he
    have hn : (F.supp i).Nonempty := ⟨x,hx⟩
    by_cases h : F.supp i ⊆ P <;> simp [X.crosses,he,h,hn]
  · have hn : ¬ ((F.supp i).Nonempty ∧ F.supp i ⊆ P) := fun h => he (stays_meets h)
    simp [X.crosses,he,hn]

end TwoD.D
