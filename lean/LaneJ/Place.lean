import LaneJ.TrialCuts
import LaneJ.History

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {S : Type} [Fintype S] [DecidableEq S] {a : Axes S} {d : Sites S}
variable {h r k i s j : ℕ} {e : Track} {w : Removal} {X Y : Alg d}
variable {A B C M N t : ℝ} {D : Drive d}
open Real
set_option maxHeartbeats 1700000
variable {T : Trial d} {m : Auxiliary d} {F G₀ P Z : Alg d}


variable {b : Bool}

theorem separated_band (a : Axes S) (r k : ℕ) :
    Disjoint (inner a r k ∪ outer a r k) (slab a r k 2) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  have hm := (Finset.mem_filter.mp hy).2
  unfold offset at hm
  rcases Finset.mem_union.mp hx with hx|hx <;>
    have := (Finset.mem_filter.mp hx).2 <;> omega

theorem separated_halves (a : Axes S) (r k : ℕ) :
    Disjoint (inner a r k) (outer a r k) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  have h₁ := (Finset.mem_filter.mp hx).2
  have h₂ := (Finset.mem_filter.mp hy).2
  omega

theorem separated_ends (a : Axes S) (r k : ℕ) :
    Disjoint (sideCollar a r k true) (sideCollar a r k false) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  have h₁ := (Finset.mem_filter.mp hx).2.1
  have h₂ := (Finset.mem_filter.mp hy).2.1
  simp only [ite_true,Bool.false_eq_true,ite_false] at h₁ h₂
  omega

theorem paired_hat (hl : Layout a h r k) (hh : paired a h r k b X) :
    splitHat a r k b X := by
  have hp (lo : Bool) : perSite a h r k b lo (pieceOf a r k b lo) := by
    intro i s e he ht hd x hx
    have hm := hl.collars i s b e he ht
    rw [hd] at hm
    exact Finset.mem_filter.mpr ⟨hm.1 hx,fun hb => hm.2 hb x hx⟩
  obtain ⟨Y,Z,hx,hy,hz⟩ := hh
  exact ⟨Y,Z,hx,hy _ (hp true),hz _ (hp false)⟩

theorem split_at_history (hp : Trail d a k i P r) (hl : Lists a h r k T m) :
    ∃ Y Z, T.Fr*P = Y*Z ∧ Supported d (inner a r k) Y ∧ Supported d (outer a r k) Z := by
  obtain ⟨X,Y,hx,hi,ho⟩ := hl.separate
  have ht : Supported d (inner a r k) P := trail_gap hp
  have hc := (supported_prod _ _ _ _ ht ho).2 (separated_halves a r k)
  exact ⟨X*P,Y,by rw [hx,mul_assoc,← hc.eq,mul_assoc],sup_mul hi ht,ho⟩

theorem before_early (hl : Lists a h r k T m) (hr : r ≤ 60*h) :
    before T h r P = T.Fr*P := by
  rw [before,hl.exactNear hr,conjTranspose_one,one_mul,trimmedF,ite_eq_left hr]

theorem missing_middle (hl : Lists a h r k T m) (hp : Trail d a k i P r)
    (hb : Supported d (inner a r k ∪ outer a r k) (T.Fr*P)) :
    Supported d (a.active \ middle a r k (shorter h r)) (before T h r P) := by
  have hs : inner a r k ∪ outer a r k ⊆ a.active \ middle a r k (shorter h r) := by
    intro x hx
    apply Finset.mem_sdiff.mpr
    refine ⟨?_,?_⟩
    · rcases Finset.mem_union.mp hx with hx|hx <;> exact (Finset.mem_filter.mp hx).1
    · intro ht
      obtain ⟨hu,hd⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp ht).1
      exact Finset.disjoint_left.mp (separated_band a r k) hx (Finset.mem_filter.mpr ⟨hu,by omega⟩)
  by_cases hr : r ≤ 60*h
  · rw [before_early hl hr]; exact supported_mono hs hb
  rw [before,trimmedF,ite_eq_right hr]
  have hm (x : S) (hx : x ∈ middle a r k (shorter h r)) :
      x ∈ farPatch a r k ∧ k ≤ a.d x := by
    obtain ⟨hc,hq⟩ := Finset.mem_filter.mp hx
    obtain ⟨hu,hd⟩ := Finset.mem_filter.mp hc
    simp [shorter,not_le.mp hr] at hq
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hu,by omega⟩,by omega⟩,hq⟩
  refine sup_mul (sup_mul (sup_star (supported_mono ?_ hl.near))
    (supported_mono ?_ (hl.omitFar (not_le.mp hr))))
    (supported_mono (Finset.subset_union_left.trans hs) (trail_gap hp))
  · intro x hx
    obtain ⟨ha,hb,_⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_sdiff.mpr ⟨ha,fun hx => by have := (hm x hx).2; omega⟩
  · intro x hx
    obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨ha,fun hx => hb (hm x hx).1⟩

theorem far_commute (ht : Layout a h r k) (hl : Lists a h r k T m)
    (hp : Trail d a k i P r) (hb : Supported d (inner a r k ∪ outer a r k) (T.Fr*P)) :
    Commute T.Ufᴴ (trimmedF T h r*P) := by
  have hu := sup_star (hl.far (farSide a r k (shorter h r)) (fun _ _ _ he hs =>
    ht.far _ _ _ _ he hs))
  by_cases hr : r ≤ 60*h
  · rw [trimmedF,ite_eq_left hr]
    simp only [shorter,decide_eq_false (not_lt.mpr hr),farSide,Bool.false_eq_true,ite_false] at hu
    exact (supported_prod _ _ _ _ hu hb).2 (separated_band a r k).symm
  rw [trimmedF,ite_eq_right hr]
  simp only [shorter,decide_eq_true (not_le.mp hr),farSide,ite_true] at hu
  have hs : inner a r k ⊆ a.active \ farPatch a r k := by
    intro x hx
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hx
    apply Finset.mem_sdiff.mpr
    refine ⟨ha,fun hy => ?_⟩
    have := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
    unfold offset at this
    omega
  exact (supported_prod _ _ _ _ hu
    (sup_mul (hl.omitFar (not_le.mp hr)) (supported_mono hs (trail_gap hp)))).2
      (Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx)

theorem placed (ht : Layout a h r k) (hl : Lists a h r k T m)
    (hp : Trail d a k i P r) : Placed a h r k T m P := by
  have hh := split_at_history hp hl
  have hs : Supported d (inner a r k ∪ outer a r k) (T.Fr*P) := by
    obtain ⟨X,Y,hx,hi,ho⟩ := hh
    rw [hx]; exact (supported_prod _ _ _ _ hi ho).1
  refine ⟨before_early hl,?_,missing_middle hl hp hs,hh,hs,separated_band ..,separated_ends ..,
    paired_hat ht hl.hatA,paired_hat ht hl.hatB⟩
  have hc := far_commute ht hl hp hs
  simp only [branch,leftRel,conjTranspose_mul,before,mul_assoc]
  rw [hc.eq,mul_assoc]

end TwoD.J
