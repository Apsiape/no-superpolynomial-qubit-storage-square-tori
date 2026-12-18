import LaneX.Bounds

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


open Real
open TwoD.J (posSquare rotation chart atSite)
set_option maxHeartbeats 580000
variable {a s t : Finset (Torus L)} {P : Alg (doubled e)} {G K V W D U X Y : Alg e}
variable {i : Torus n} {f : TwoD.J.Frame e n} {x : Torus L} {j : ℕ} {p : ℝ → ℝ}

theorem turn_norm (hg : Growth (chart g f i) p V) (hu : rotation U)
    (hs : Supported e (atSite (chart g f i) x j) U) :
    ‖similarity V U‖ ≤ exp (p 1*((j:ℝ)+1)) := by
  have ht := hg.acts 1 le_rfl ((chart g f i).R x) ((chart g f i).d x) j U
    (supported_mono (TwoD.J.site_envelope ..) hs)
  exact (TwoD.J.expanded_norm zero_le_one ht).trans
    (mul_le_of_le_one_right (exp_pos _).le (rotation_small hu))

theorem turn_hat (hg : Growth (chart g f i) p V) (hu : rotation U)
    (hs : Supported e (atSite (chart g f i) x j) U) :
    Window (2*p 1*((j:ℝ)+1)) (amp U (posSquare V)) (posSquare V) := by
  rw [mul_assoc]
  exact turn_square hg.unit hu (turn_norm hg hu hs) (turn_norm hg (rotation_star hu) (sup_star hs))

theorem merge_window_left (hp : Cup e s P) (hy : Supported e sᶜ Y) (hy' : 0 ≤ Y)
    (a : Finset (Torus L)) (ht : Window C U X) :
    Window C (merge a P U Y) (merge a P X Y) := by
  unfold Window OrderBand
  rw [← (merge_scale _ _ _ _ _).1,← (merge_scale _ _ _ _ _).1]
  exact ⟨merge_left hp hy a hy' ht.1,merge_left hp hy a hy' ht.2⟩

theorem merge_window_right (hp : Cup e s P) (hx : 0 ≤ X) (hy : Supported e sᶜ Y)
    (hu : Supported e sᶜ U) (a : Finset (Torus L)) (ht : Window C U Y) :
    Window C (merge a P X U) (merge a P X Y) := by
  unfold Window OrderBand
  rw [← (merge_scale _ _ _ _ _).2,← (merge_scale _ _ _ _ _).2]
  exact ⟨merge_right hp (sup_smul _ hy) hu a hx ht.1,merge_right hp hu (sup_smul _ hy) a hx ht.2⟩

theorem turn_first (hp : Cup e s P) (hy : Supported e sᶜ Y) (hy' : 0 ≤ Y)
    (hG : Supported e sᶜ G) (hK : Supported e sᶜ K)
    (hg : Growth (chart g f i) p V) (hu : rotation U)
    (hs : Supported e (atSite (chart g f i) x j) U) (ht : Supported e s U)
    (a : Finset (Torus L)) :
    Window (2*p 1*((j:ℝ)+1))
      (amp U (amp K (merge a P (amp G (posSquare V)) Y)))
      (amp K (merge a P (amp G (posSquare V)) Y)) := by
  have hf := sup_t (sup_star ht)
  have hh : Uᴴᵀᴴᵀ = U := by rw [rev_adj,transpose_transpose,conjTranspose_conjTranspose]
  have he := pull_A hp hf hy a (amp G (posSquare V))
  rw [hh,amp_swap (commute_of hf hG disjoint_compl_right)] at he
  rw [amp_swap (commute_of ht hK disjoint_compl_right),← he]
  exact window_amp (merge_window_left hp hy hy' a (window_amp
    (turn_hat hg (rotation_trans (rotation_star hu)) (sup_t (sup_star hs))) G)) K

theorem turn_second (hp : Cup e s P) (ha : s ⊆ a) (ht : Disjoint t a)
    (hx : 0 ≤ X) (hW : Supported e sᶜ W) (hd : Supported e sᶜ D)
    (hK : Supported e tᶜ K) (hc : Supported e tᶜ D) (hw : Commute W D)
    (hg : Growth (chart g f i) p W) (hu : rotation U)
    (hs : Supported e (atSite (chart g f i) x j) U) (hv : Supported e t U) :
    Window (2*p 1*((j:ℝ)+1))
      (amp U (amp K (merge a P X (amp W (posSquare D)))))
      (amp K (merge a P X (amp W (posSquare D)))) := by
  have he : amp W (posSquare D) = amp D (posSquare W) := by
    rw [eq_square,hw.eq,eq_square]
  have hy := support_amp hd (square_on hW)
  rw [he,amp_swap (commute_of hv hK disjoint_compl_right),← pull_B hp hv ht ha,
    amp_swap (commute_of hv hc disjoint_compl_right)]
  exact window_amp (merge_window_right hp hx hy
    (support_amp hd (support_amp (inside_compl (ht.mono_right ha) hv) (square_on hW))) a
    (window_amp (turn_hat hg hu hs) D)) K

def Verify (g : Mesh L n h) (f : TwoD.J.Frame e n) (i : Torus n)
    (Z : Finset (Torus L)) (H : ℝ) (X : Alg e) :=
  ∀ (x : Torus L) (j : ℕ) (l : Bool) (U : Alg e), rotation U → Supported e Z U →
    Supported e (atSite (chart g f i) x j ∩ TwoD.J.tape g l) U →
    Window (H*((j:ℝ)+1)) (amp U X) X

theorem pair_verify {b : Bool} (hp : Cup e s P) (ha : s ⊆ a) (hb : Disjoint t a)
    (hs : s ⊆ TwoD.J.tape g (!b)) (ht : t ⊆ TwoD.J.tape g b)
    (hG : Supported e sᶜ G) (hK : Supported e (s ∪ t)ᶜ K)
    (hd : Supported e (s ∪ t)ᶜ D) (hw : Supported e sᶜ W) (hc : Commute W D)
    (h₁ : Growth (chart g f i) p V) (h₂ : Growth (chart g f i) p W) (hr : 2*p 1 ≤ H) :
    Verify g f i (s ∪ t) H (pairedState a P G K V W D) := by
  intro x j l U hu hz hv
  have hy := supported_mono (Finset.compl_subset_compl.mpr
    (Finset.subset_union_left (s₁ := s) (s₂ := t))) hd
  have hX := supported_mono Finset.inter_subset_left hv
  have hY := keep_both hz (supported_mono Finset.inter_subset_right hv)
  apply window_more _ (pair_positive hp hy hw a G K V).1
    (mul_le_mul_of_nonneg_right hr (by positivity))
  by_cases he : l = b
  · subst l
    have hv' : Supported e t U := by
      refine supported_mono ?_ hY
      intro y h
      rcases Finset.mem_inter.mp h with ⟨h,hy⟩
      exact (Finset.mem_union.mp h).resolve_left fun h' => Finset.disjoint_left.mp
        (tape_disjoint g b) (hs h') hy
    exact turn_second hp ha hb (amp_pos _ (square_pos _)) hw hy
      (supported_mono (Finset.compl_subset_compl.mpr Finset.subset_union_right) hK)
      (supported_mono (Finset.compl_subset_compl.mpr Finset.subset_union_right) hd)
      hc h₂ hu hX hv'
  · have he' : l = !b := by cases l <;> cases b <;> simp_all
    subst l
    have hv' : Supported e s U := by
      refine supported_mono ?_ hY
      intro y h
      rcases Finset.mem_inter.mp h with ⟨h,hy⟩
      exact (Finset.mem_union.mp h).resolve_right fun h' => Finset.disjoint_left.mp
        (tape_disjoint g b) hy (ht h')
    exact turn_first hp (support_amp hw (square_on hy)) (amp_pos _ (square_pos _)) hG
      (supported_mono (Finset.compl_subset_compl.mpr Finset.subset_union_left) hK)
      h₁ hu hX hv' a

end TwoD.X
