import LaneX.Pair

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


open TwoD.J (posSquare rotation Trial before Placed SectorCuts branch Axes middle slab)
set_option maxHeartbeats 600000
variable {a b c s : Finset (Torus L)} {G D : Alg e} {P : Alg (doubled e)}
variable {T : Trial e} {M : TwoD.J.Auxiliary e} {u k : ℕ} {α : Axes (Torus L)}

structure Situated (a b c : Finset (Torus L)) (T : Trial e) (M : TwoD.J.Auxiliary e) : Prop where
  ab : Disjoint a b
  ac : Disjoint a c
  bc : Disjoint b c
  adj : M.A0.IsHermitian
  rot : Supported e a T.U
  back : Supported e b M.UB
  fa : Supported e a M.FA
  fb : Supported e b M.FB
  ha : Supported e a M.HA
  hb : Supported e b M.HB
  ga : Supported e a M.A0
  gb : Supported e b M.B0
  gc : Supported e c M.GC

theorem zone_site (F : Interaction e) (α : Axes (Torus L)) (u k : ℕ)
    (l : Bool) (s : Finset (Torus L)) :
    Supported e s (zoneU F α u k l s) ∧ Supported e s (zoneF F α u k l s) := by
  exact local_restore (part_herm F _) (part_herm F _)
    (part_local F fun _ hj => hj.1.2) (part_local F fun _ hj => hj.1.2)

theorem situated {i : Torus n} {l : Bool} {E : ℝ → ℝ}
    (R : Recipe g F α i l u k E A B) :
    Situated (sector g i (!l)) (sector g i l) (centralSites g i) (trialOf R) (auxOf R) := by
  refine ⟨sectors_disjoint ..,sector_central ..,sector_central ..,?_,(zone_site ..).1,
    (zone_site ..).1,(zone_site ..).2,(zone_site ..).2,(hat_local R.first).1,(hat_local R.second).1,
    ?_,?_,half_local (inside_local F _)⟩
  · exact boltz_herm (part_herm F _) _
  · exact half_local (part_local F (p := fun j => confinedTerm _ (F.supp j) ∧
      oneZone α u k (TwoD.J.shorter h u) (F.supp j)) fun _ hj => hj.1.2)
  · exact half_local (part_local F (p := fun j => confinedTerm _ (F.supp j) ∧
      oneZone α u k false (F.supp j)) fun _ hj => hj.1.2)

theorem inside_compl {s t : Finset S} {X : Alg d} (hd : Disjoint s t)
    (hx : Supported d s X) : Supported d tᶜ X :=
  supported_mono (fun _ h => Finset.mem_compl.mpr (Finset.disjoint_left.mp hd h)) hx

theorem middle_slab (a : Axes S) (r k : ℕ) (b : Bool) : middle a r k b ⊆ slab a r k 2 := by
  intro x hx
  obtain ⟨hx,h₁⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hx).1
  exact Finset.mem_filter.mpr ⟨hx,by omega⟩

theorem trial_supports (hl : Situated a b c T M) (hs : s ⊆ a)
    (hm : s ⊆ middle α u k (TwoD.J.shorter h u)) (ht : Placed α h u k T M D) :
    Supported e sᶜ M.FB ∧ Supported e sᶜ M.HB ∧ Supported e sᶜ (before T h u D) ∧
      Supported e sᶜ (T.Fr*D) := by
  have hd := (hl.ab.mono_left hs).symm
  exact ⟨inside_compl hd hl.fb,inside_compl hd hl.hb,
    inside_compl (Finset.disjoint_left.mpr (fun _ hx hy =>
      (Finset.mem_sdiff.mp hx).2 (hm hy))) ht.disjoint,
    inside_compl (ht.gap.mono_right (hm.trans (middle_slab ..))) ht.inside⟩

theorem undo_word (hl : Situated a b c T M) (hc : SectorCuts G T M)
    (ht : Placed α h u k T M D) :
    G * branch h u T D = M.UB * ((M.B0*M.GC)*(M.FAᴴ*M.A0)) * M.FB * before T h u D * T.Ufᴴ := by
  have hd := Finset.disjoint_union_right.mpr ⟨hl.ab,hl.ac⟩
  have hv := (supported_prod _ _ _ _ hl.gb hl.gc).1
  have h₁ := commute_of hl.rot
    (supported_mono (Finset.union_subset Finset.subset_union_left
      (Finset.Subset.refl (b ∪ c))) (supported_prod _ _ _ _ hl.back
      (sup_mul hv (supported_mono Finset.subset_union_left hl.fb))).1) hd
  have h₂ := commute_of (sup_mul (sup_star hl.fa) hl.ga)
    (sup_mul (supported_mono Finset.subset_union_left hl.back) hv) hd
  have h₃ := commute_of hl.fb hl.gc hl.bc
  have he : M.GB * M.GC = M.UB * (M.B0 * M.GC * M.FB) := by
    rw [hc.otherSide,mul_assoc,h₃.eq]
    simp only [mul_assoc]
  rw [ht.cancel,hc.halves,mul_assoc M.GA,he,hc.protectedSide]
  calc
    _ = (M.FAᴴ*M.A0)*T.Uᴴ*((M.UB*(M.B0*M.GC*M.FB))*T.U)*before T h u D*T.Ufᴴ := by
      simp only [mul_assoc]
    _ = _ := by
      rw [h₁.symm.eq,← mul_assoc,mul_assoc (M.FAᴴ*M.A0),hc.restored.2,mul_one,← mul_assoc M.UB,
        ← mul_assoc,h₂.eq]
      simp only [mul_assoc]

theorem square_mul (U V : Op ι) : posSquare (U*V) = amp U (posSquare V) := by
  simp only [amp,posSquare,conjTranspose_mul,mul_assoc]

theorem undo_square (hl : Situated a b c T M) (hc : SectorCuts G T M)
    (ht : Placed α h u k T M D) :
    amp G (posSquare (branch h u T D)) =
      amp M.UB (amp (M.B0*M.GC*(M.FAᴴ*M.A0)) (amp M.FB (posSquare (before T h u D)))) := by
  rw [← square_mul,undo_word hl hc ht,square_mul,show posSquare T.Ufᴴ = (1 : Alg e) by
    rw [posSquare,conjTranspose_conjTranspose,hc.far.2],show ∀ W : Alg e, amp W 1 = posSquare W by
      intro W; simp [posSquare,amp],square_mul,compose_amp,compose_amp]

end TwoD.X
