import LaneX.Undo

noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.X
open TwoD.B
open TwoD.J (Mesh Slots doubled drawn route layers original)

set_option linter.unusedSectionVars false

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {F : Interaction e}
variable {d₀ z m : ℕ} {r J β C c A B H Q q : ℝ} {t : PerRates}

set_option maxHeartbeats 480000


set_option maxHeartbeats 600000
variable {a s t v w z : Finset (Torus L)} {X Y U V : Alg e} {P : Alg (doubled e)}

theorem block_comm (hp : Cup e s P) (hy : Supported e sᶜ Y) (hu : Supported e s U)
    (hc : Commute X U) (a : Finset (Torus L)) :
    Commute (merge a P X Y) Uᵀ := by
  have h₁ := commute_of (wire_layers hu Finset.univ) (wire_layers hy a)
    (disjoint_layers disjoint_compl_right)
  have h₂ := commute_of (wire_layers (sup_t hu) ∅) (wire_layers hy a)
    (disjoint_layers disjoint_compl_right)
  have h₃ : Commute (hid e X) (hid e U) := by rw [Commute,SemiconjBy,← map_mul,← map_mul,hc.eq]
  change Commute (hid e U) _ at h₁
  change Commute (vis e Uᵀ) _ at h₂
  apply wire_injective e ∅
  rw [map_mul,map_mul]
  change vis e _ * vis e _ = vis e _ * vis e _
  rw [show_merge,← keep_left (vis_sup _),← keep_right (vis_sup _),packet]
  simp only [mul_assoc]
  rw [← h₂.eq,← mul_assoc P,← cup_return hp hu,mul_assoc P,h₁.eq]
  rw [← mul_assoc P,← mul_assoc,← keep_cycle (hid_sup U) (face_rear _)]
  rw [← mul_assoc,← h₃.eq,mul_assoc,← mul_assoc (hid e U),cup_flip hp hu]
  simp only [← mul_assoc,(vis_hid _ _).eq]

theorem merge_surface (hp : Cup e s P) (hy : Supported e v Y) (X : Alg e) (a : Finset (Torus L)) :
    Supported e (s ∪ (v \ a)) (merge a P X Y) := by
  apply wire_local ∅
  change Supported _ _ (vis e _)
  rw [show_merge]
  have ht := (supported_prod _ _ _ _ (hid_sup X)
    (supported_prod _ _ _ _ hp.sites (wire_site hy a)).1).1
  refine supported_mono ?_ (keep_both (keep_support _ _) (keep_restrict _ ht))
  intro p hp'
  obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hp'
  have hh := (face_mem _).mp h₁
  rw [port_mem]
  refine ⟨?_,by simpa using hh⟩
  rcases Finset.mem_union.mp h₂ with hb|ha
  · exact (Finset.disjoint_left.mp (face_rear _) h₁ hb).elim
  rcases Finset.mem_union.mp ha with hl|ha
  · exact Finset.mem_union_left _ (Finset.mem_filter.mp hl).2
  obtain ⟨hv,he⟩ := (port_mem p).mp ha
  exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv,fun h =>
    Bool.noConfusion (hh.symm.trans (he.trans (decide_eq_true h)))⟩)

theorem merge_support (hp : Cup e s P) (hx : Supported e w X) (hy : Supported e v Y)
    (hd : Disjoint v s) (a : Finset (Torus L)) :
    Supported e (s ∩ w ∪ (v \ a)) (merge a P X Y) := by
  apply support_iff_miss.mpr
  intro x hx' i j
  by_cases hs : x ∈ s
  · have hw : x ∉ w := fun hw => hx' (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hs,hw⟩))
    have hu := supported_mono (Finset.singleton_subset_iff.mpr hs) (single_sup e x j i)
    have hc := block_comm hp (inside_compl hd hy) hu (support_iff_miss.mp hx x hw j i) a
    rwa [transpose_unit] at hc
  · exact support_iff_miss.mp (merge_surface hp hy X a) x
      (fun h => hx' (Finset.mem_union_right _ ((Finset.mem_union.mp h).resolve_left hs))) i j

end TwoD.X
