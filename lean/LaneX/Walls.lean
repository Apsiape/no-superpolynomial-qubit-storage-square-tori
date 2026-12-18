import LaneJ.Inputs
import LaneB.CountBins
import LaneB.Conjugate
import LaneB.Decoupled
import LaneB.Families

noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.X
open TwoD.B TwoD.J

set_option linter.unusedSectionVars false

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {F : Interaction e}
variable {d₀ z m : ℕ} {r J β C c A B H Q q : ℝ} {t : PerRates}

variable {I : Type} [Fintype I] [DecidableEq I]
variable {w : I → Finset S} {D : Interaction d}

def meets (s a : Finset S) := ∃ x ∈ a, x ∈ s

def crosses (s a : Finset S) := meets s a ∧ ¬a ⊆ s

def apart (D : Interaction d) (w : I → Finset S) :=
  ∀ j i k, meets (w i) (D.supp j) → meets (w k) (D.supp j) → i = k

def kept (D : Interaction d) (w : I → Finset S) (j : Fin D.count) :=
  ¬∃ i, crosses (w i) (D.supp j)

def weightedTerms (D : Interaction d) (f : Fin D.count → ℝ) : Interaction d where
  count := D.count
  supp := D.supp
  term := fun i => f i • D.term i
  herm := fun i => (D.herm i).smul (show IsSelfAdjoint (f i) by simp [IsSelfAdjoint])
  localTerm := fun i => supported_scale (D.localTerm i) _

def stage (D : Interaction d) (w : I → Finset S) (t : ℝ) :=
  weightedTerms D (fun j => if kept D w j then 1 else t)

def part (D : Interaction d) (p : Fin D.count → Prop) :=
  ∑ j, if p j then D.term j else 0

theorem part_eq (D : Interaction d) (p : Fin D.count → Prop) :
    part D p = ∑ j ∈ Finset.univ.filter p, D.term j := by
  rw [part,Finset.sum_filter]

theorem part_herm (D : Interaction d) (p : Fin D.count → Prop) :
    (part D p).IsHermitian := by
  rw [part_eq]
  unfold Matrix.IsHermitian
  rw [conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => (D.herm i).eq

theorem part_local (D : Interaction d) {p : Fin D.count → Prop} {s : Finset S}
    (hp : ∀ j, p j → D.supp j ⊆ s) : Supported d s (part D p) := by
  rw [part_eq]
  exact supported_sum _ fun i hi => supported_mono (hp i (Finset.mem_filter.mp hi).2) (D.localTerm i)

def insideH (D : Interaction d) (s : Finset S) :=
  part D fun j => (D.supp j).Nonempty ∧ D.supp j ⊆ s

def wall (D : Interaction d) (s : Finset S) :=
  part D fun j => crosses s (D.supp j)

def outsideH (D : Interaction d) (w : I → Finset S) :=
  part D fun j => ¬∃ i, meets (w i) (D.supp j)

theorem inside_local (D : Interaction d) (s : Finset S) :
    Supported d s (insideH D s) :=
  part_local D fun _ h => h.2

theorem outside_local (D : Interaction d) (w : I → Finset S) :
    Supported d (Finset.univ.biUnion w)ᶜ (outsideH D w) := by
  apply part_local
  intro j hj x hx
  apply Finset.mem_compl.mpr
  intro he
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp he
  exact hj ⟨i,x,hx,hi⟩

theorem stage_sheet (hs : Sheet d₀ r J z F) (v : I → Finset (Torus L))
    {u : ℝ} (hu : |u| ≤ 1) : Sheet d₀ r J z (stage F v u) := by
  refine ⟨hs.1,fun j => ⟨?_,(hs.2 j).2⟩⟩
  change ‖(if kept F v j then (1:ℝ) else u) • F.term j‖ ≤ J
  rw [norm_smul,Real.norm_eq_abs]
  apply le_trans _ (hs.2 j).1
  exact mul_le_of_le_one_left (norm_nonneg _) (by split <;> simp [hu])

theorem wall_sum (ha : apart D w) :
    (∑ i, wall D (w i)) = part D (fun j => ¬kept D w j) := by
  unfold wall part
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : kept D w j
  · rw [ite_eq_right (not_not.mpr h)]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right (fun hx => h ⟨i,hx⟩)
  · rw [ite_eq_left h]
    obtain ⟨i,hi⟩ := not_not.mp h
    rw [Finset.sum_eq_single i,ite_eq_left hi]
    · intro k _ hk
      exact ite_eq_right fun hx => hk (ha j k i hx.1 hi.1)
    · simp

theorem stage_energy (ha : apart D w) (t : ℝ) :
    energy (stage D w t) = energy (stage D w 0) + t • (∑ i, wall D (w i)) := by
  rw [wall_sum ha]
  change (∑ j, (if kept D w j then (1:ℝ) else t) • D.term j) =
    (∑ j, (if kept D w j then (1:ℝ) else 0) • D.term j) + t • part D _
  rw [part,Finset.smul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by by_cases h : kept D w j <;> simp [h]

theorem energy_split (ha : apart D w) :
    energy D = energy (stage D w 0) + ∑ i, wall D (w i) := by
  have he : energy (stage D w 1) = energy D := by
    change (∑ j, (if kept D w j then (1:ℝ) else 1) • D.term j) = _
    simp [energy]
  rw [← he,stage_energy ha,one_smul]

theorem stage_zero (ha : apart D w) :
    energy (stage D w 0) = outsideH D w + ∑ i, insideH D (w i) := by
  unfold outsideH insideH part
  rw [Finset.sum_comm]
  simp only [energy,stage,weightedTerms,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hit {i} (he : (D.supp j).Nonempty ∧ D.supp j ⊆ w i) :
      meets (w i) (D.supp j) := by
    obtain ⟨⟨x,hx⟩,hs⟩ := he
    exact ⟨x,hx,hs hx⟩
  by_cases h : ∃ i, meets (w i) (D.supp j)
  · rw [ite_eq_right (not_not.mpr h),zero_add]
    obtain ⟨i,hi⟩ := h
    rw [Finset.sum_eq_single i]
    · have hk : kept D w j ↔ D.supp j ⊆ w i := by
        refine ⟨fun hn => Classical.byContradiction fun hn' => hn ⟨i,hi,hn'⟩,?_⟩
        rintro hsub ⟨k,hk,hk'⟩
        exact hk' (ha j i k hi hk ▸ hsub)
      obtain ⟨x,hx,_⟩ := hi
      have hn : (D.supp j).Nonempty := ⟨x,hx⟩
      by_cases h : D.supp j ⊆ w i <;> simp [hk,hn,h]
    · exact fun k _ hki => ite_eq_right fun hx => hki (ha j k i (hit hx) hi)
    · simp
  · have hk : kept D w j := fun ⟨i,hi⟩ => h ⟨i,hi.1⟩
    rw [ite_eq_left h,ite_eq_left hk,one_smul,Finset.sum_eq_zero,add_zero]
    exact fun i _ => ite_eq_right fun hx => h ⟨i,hit hx⟩

theorem stage_decoupled (D : Interaction d) (w : I → Finset S) (i : I) :
    decoupled (w i) (energy (stage D w 0)) := by
  refine ⟨part D (fun j => kept D w j ∧ ¬meets (w i) (D.supp j)),
    part D (fun j => kept D w j ∧ meets (w i) (D.supp j)),?_,?_,?_⟩
  · simp only [energy,stage,weightedTerms,part,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      by_cases h : kept D w j <;> by_cases g : meets (w i) (D.supp j) <;> simp [h,g]
  · exact part_local D fun j hj x hx => Finset.mem_compl.mpr fun h => hj.2 ⟨x,hx,h⟩
  · exact part_local D fun j hj => Classical.byContradiction fun h => hj.1 ⟨i,hj.2,h⟩

theorem scale_sheet (hs : Sheet d₀ r J z F) (hβ : 0 < β) :
    Sheet d₀ r (β*J) z (scaled F β) := by
  refine ⟨hs.1,fun i => ⟨?_,(hs.2 i).2⟩⟩
  change ‖β • F.term i‖ ≤ β*J
  rw [norm_smul,Real.norm_of_nonneg hβ.le]
  exact mul_le_mul_of_nonneg_left (hs.2 i).1 hβ.le

end TwoD.X
