import LaneX.Organize
import LaneJ.Place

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

set_option maxHeartbeats 1100000
variable {a : Axes S} {u k : ℕ} {E : ℝ → ℝ} {W : ChartTable d}
variable {p q₁ q₂ : ℕ → Address → Prop}

theorem selected_local (hw : Listed a h u k E W) {s : Finset S}
    (hp : ∀ i ∈ W.radii, ∀ z ∈ W.sites, p i z → rootBall a h u k z.2 z.1 i ⊆ s) :
    Supported d s (endFlow (selectTerms W p)) :=
  left_supported (drive_cont (select_listed hw _)) (select_support hw hp) _

theorem select_split (W : ChartTable d) (he : ∀ s z, p s z ↔ q₁ s z ∨ q₂ s z)
    (hd : ∀ s z, q₁ s z → ¬q₂ s z) :
    driveSum (selectTerms W p) = fun t =>
      driveSum (selectTerms W q₁) t + driveSum (selectTerms W q₂) t := by
  funext t
  simp only [driveSum,selectTerms,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun z _ => ?_
  by_cases hq : q₁ s z
  · simp [he,hq,hd s z hq]
  · simp [he,hq]

theorem select_pair (hw : Listed a h u k E W) {s₁ s₂ : Finset S}
    (hs : Disjoint s₁ s₂) (he : ∀ s z, p s z ↔ q₁ s z ∨ q₂ s z)
    (hd : ∀ s z, q₁ s z → ¬q₂ s z)
    (h₁ : ∀ i ∈ W.radii, ∀ z ∈ W.sites, q₁ i z → rootBall a h u k z.2 z.1 i ⊆ s₁)
    (h₂ : ∀ i ∈ W.radii, ∀ z ∈ W.sites, q₂ i z → rootBall a h u k z.2 z.1 i ⊆ s₂) :
    endFlow (selectTerms W p) =
      endFlow (selectTerms W q₁) * endFlow (selectTerms W q₂) := by
  unfold endFlow
  rw [select_split W he hd]
  exact left_add (drive_cont (select_listed hw q₁)) (drive_cont (select_listed hw q₂))
    (fun t s => (supported_prod _ _ _ _ (select_support hw h₁ t) (select_support hw h₂ s)).2 hs) _

def keepClean (a : Axes S) (h u k s : ℕ) (z : Address) :=
  rootBall a h u k z.2 z.1 s ⊆ inner a u k ∨ rootBall a h u k z.2 z.1 s ⊆ outer a u k

def keepCircle (a : Axes S) (h u k s : ℕ) (z : Address) :=
  Disjoint (rootBall a h u k z.2 z.1 s) (farPatch a u k)

theorem separate_clean (hw : Listed a h u k E W) {Y : Alg d} (hy : Supported d (outer a u k) Y) :
    ∃ M N, endFlow (selectTerms W (keepClean a h u k)) * Y = M*N ∧
      Supported d (inner a u k) M ∧ Supported d (outer a u k) N := by
  let p := fun s (z : Address) => rootBall a h u k z.2 z.1 s ⊆ inner a u k
  let q := fun s (z : Address) => ¬p s z ∧ rootBall a h u k z.2 z.1 s ⊆ outer a u k
  have he : ∀ s z, keepClean a h u k s z ↔ p s z ∨ q s z := by
    intro s z
    unfold keepClean p q
    tauto
  have h₁ : ∀ i ∈ W.radii, ∀ z ∈ W.sites, p i z → rootBall a h u k z.2 z.1 i ⊆ inner a u k :=
    fun _ _ _ _ hp => hp
  have h₂ : ∀ i ∈ W.radii, ∀ z ∈ W.sites, q i z → rootBall a h u k z.2 z.1 i ⊆ outer a u k :=
    fun _ _ _ _ hq => hq.2
  rw [select_pair hw (separated_halves a u k) he (fun _ _ hp hq => hq.1 hp) h₁ h₂,mul_assoc]
  exact ⟨_,_,rfl,selected_local hw h₁,support_pair (selected_local hw h₂) hy⟩

theorem separate_circle (hw : Listed a h u k E W) {Y : Alg d} (hy : Supported d (outer a u k) Y) :
    Supported d (a.active \ farPatch a u k) (endFlow (selectTerms W (keepCircle a h u k)) * Y) := by
  apply support_pair
  · apply selected_local hw
    intro s _ z _ hp x hx
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hx).1,Finset.disjoint_left.mp hp hx⟩
  · refine supported_mono ?_ hy
    intro x hx
    obtain ⟨hx,hx'⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_sdiff.mpr ⟨hx,fun hr => ?_⟩
    have h₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
    unfold offset at h₁
    omega

theorem paired_select {b : Bool} (hw : Listed a h u k E W) (hl : Layout a h u k)
    (ht : ∀ z ∈ W.sites, edge h u k z.2 b z.1) :
    paired a h u k b (endFlow (selectTerms W (fun s z => keepHat k z.2 s b z.1))) := by
  let q := fun lo s (z : Address) => keepHat k z.2 s b z.1 ∧ decide (z.1 = .low) = lo
  have he : ∀ s (z : Address), keepHat k z.2 s b z.1 ↔ q true s z ∨ q false s z := by
    intro s z
    unfold q
    cases decide (z.1 = .low) <;> simp
  have hd : ∀ s z, q true s z → ¬q false s z :=
    fun _ _ h₁ h₂ => Bool.noConfusion (h₁.2.symm.trans h₂.2)
  have hg (lo : Bool) : ∀ i ∈ W.radii, ∀ z ∈ W.sites, q lo i z →
      rootBall a h u k z.2 z.1 i ⊆ sideCollar a u k lo := by
    intro i _ z hz hq
    rw [← hq.2]
    exact (hl.collars z.2 i b z.1 (ht z hz) hq.1).1
  have hh (lo : Bool) : ∀ s, perSite a h u k b lo s →
      Supported d s (endFlow (selectTerms W (q lo))) :=
    fun _ hs => selected_local hw fun _ _ _ hz hq => hs _ _ _ (ht _ hz) hq.1 hq.2
  exact ⟨_,_,select_pair hw (separated_ends a u k) he hd (hg _) (hg _),hh true,hh false⟩

end TwoD.X
