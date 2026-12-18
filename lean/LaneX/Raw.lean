import LaneX.Choice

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


open TwoD.J (Axes sideCollar chart tape posSquare inner outer slab shorter vertex bandSites
  corner quadrant Trial Placed before CutTests trialLo trialHi rotation branch)
set_option maxHeartbeats 900000
variable {i : Torus n} {f : TwoD.J.Frame e n} {b : Bool} {u k : ℕ} {E : ℝ → ℝ}
variable {a s t Y Z : Finset (Torus L)} {P : Alg (doubled e)}
variable {T : Trial e} {M : TwoD.J.Auxiliary e} {G D : Alg e}

def exitSites (g : Mesh L n h) (f : TwoD.J.Frame e n) (i : Torus n) (b : Bool)
    (u : ℕ) (Z : Finset (Torus L)) :=
  bank (chart g f i) u true \ (sector g i (!b) ∪ Z)

structure RawBand (g : Mesh L n h) (f : TwoD.J.Frame e n) (i : Torus n) (u k : ℕ)
    (Z Y : Finset (Torus L)) (H : ℝ) (K : Interaction e) (L₁ R₁ split : Alg e) : Prop where
  sheet : Sheet ⌈H⌉₊ H H ⌈H⌉₊ K
  sectors : ∀ j, K.supp j ⊆ Z ∧ ∀ x ∈ K.supp j, ∀ y ∈ K.supp j,
    quadrant (corner g i) x = quadrant (corner g i) y
  energy_on : Supported e Z (energy K)
  separated : split = amp (boltz (1/2) (energy K)) (L₁*R₁)
  left : Supported e Yᶜ L₁ ∧ Supported e (Zᶜ ∪ sideCollar (chart g f i) u k false) L₁
  right : Supported e (Z ∪ Y) R₁ ∧ Supported e (Zᶜ ∪ sideCollar (chart g f i) u k true) R₁
  left_pos : ∃ c, Window c L₁ 1
  right_pos : ∃ c, Window c R₁ 1 ∧ 2*c ≤ H*(h:ℝ)^2
  apart : Commute L₁ R₁
  both : Verify g f i Z H (L₁*R₁)
  one : Verify g f i Z H R₁

structure Exposed (g : Mesh L n h) (f : TwoD.J.Frame e n) (i : Torus n) (b : Bool)
    (Z Y : Finset (Torus L)) (G₀ W A U : Alg e) (P : Alg (doubled e)) : Prop where
  apart : Disjoint Z Y
  inside : Z ∪ Y ⊆ vertex g i
  central : centralSites g i ⊆ Y
  bridge : 0 ≤ P
  positive : 0 ≤ A
  gate : Supported e (sector g i b) U
  unitary : rotation U
  actual : keep (doubled e) (face L) P = vis e A
  old : amp (wire e (sector g i (!b)) U)
      (keep (doubled e) (ports (sector g i (!b)) Finset.univ) P) =
      wire e (sector g i (!b)) (amp G₀ W)
  patch : Supported e (TwoD.J.patchSites g f i) (amp G₀ W)

def viewOf (a : Finset (Torus L)) (P : Alg (doubled e)) (T : Trial e)
    (M : TwoD.J.Auxiliary e) (D : Alg e) (h u : ℕ) :=
  pairedState a P M.A0 (M.B0*M.GC) M.FA M.FB (before T h u D)

def refOf (a : Finset (Torus L)) (P : Alg (doubled e)) (T : Trial e)
    (M : TwoD.J.Auxiliary e) (D : Alg e) :=
  pairedState a P M.A0 (M.B0*M.GC) M.HA M.HB (T.Fr*D)

def extOf (a : Finset (Torus L)) (P : Alg (doubled e)) (T : Trial e)
    (M : TwoD.J.Auxiliary e) (D : Alg e) (h u : ℕ) :=
  extension a P M.A0 (M.B0*M.GC) M.FA M.FB (before T h u D)

theorem exit_inside (hh : 0 < h) (hu : u ≤ 66*h) (hz : Z ⊆ vertex g i)
    (f : TwoD.J.Frame e n) (b : Bool) :
    Z ∪ exitSites g f i b u Z ⊆ vertex g i :=
  Finset.union_subset hz (Finset.sdiff_subset.trans (bank_vertex hh hu ..))

theorem exit_central (hh : 0 < h) (hu : 54*h ≤ u)
    (hs : s ⊆ sector g i (!b)) (ht : t ⊆ sector g i b) (f : TwoD.J.Frame e n) :
    centralSites g i ⊆ exitSites g f i b u (s ∪ t) := by
  intro x hx
  refine Finset.mem_sdiff.mpr ⟨central_bank hh hu g f i hx,?_⟩
  have h₁ := Finset.disjoint_right.mp (sector_central g i (!b)) hx
  have h₂ := Finset.disjoint_right.mp (sector_central g i b) hx
  exact fun h => (Finset.mem_union.mp h).elim h₁ fun ht' =>
    (Finset.mem_union.mp ht').elim (fun h => h₁ (hs h)) (fun h => h₂ (ht h))

theorem exit_apart (g : Mesh L n h) (f : TwoD.J.Frame e n) (i : Torus n) (b : Bool)
    (u : ℕ) (Z : Finset (Torus L)) : Disjoint Z (exitSites g f i b u Z) :=
  Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_right _ hx)

theorem expose (hh : 0 < h) (hu : 54*h ≤ u) (hu' : u ≤ 66*h)
    (hl : Situated (sector g i (!b)) (sector g i b) (centralSites g i) T M)
    (hc : TwoD.J.SectorCuts G T M) (ht : Placed (chart g f i) h u k T M D)
    (hs : s ⊆ sector g i (!b)) (hw : t ⊆ sector g i b)
    (hm : s ⊆ TwoD.J.middle (chart g f i) u k (shorter h u)) (hp : Cup e s P) :
    Exposed g f i b (s ∪ t) (exitSites g f i b u (s ∪ t)) G (posSquare (branch h u T D))
      (viewOf (sector g i (!b)) P T M D h u) M.UB (extOf (sector g i (!b)) P T M D h u) := by
  obtain ⟨hv,_,hx,_⟩ := trial_supports hl hs hm ht
  have h₁ := pair_positive hp hx hv (sector g i (!b)) M.A0 (M.B0*M.GC) M.FA
  have h₂ := (supported_prod _ _ _ _ hl.gb hl.gc).1
  refine ⟨exit_apart ..,exit_inside hh hu' (Finset.union_subset (hs.trans Finset.inter_subset_left)
    (hw.trans Finset.inter_subset_left)) _ _,exit_central hh hu hs hw _,h₁.2,h₁.1,
    hl.back,hc.other,extension_face hl.adj _ _ _ _ _ _,?_,?_⟩
  · rw [extOf,extension_old hp hs hl.ga hl.fa h₂
      (Finset.disjoint_union_left.mpr ⟨hl.ab.symm,hl.ac.symm⟩),undo_square hl hc ht,← wire_amp]
  · have hA : sector g i (!b) ⊆ TwoD.J.patchSites g f i :=
      Finset.inter_subset_left.trans Finset.subset_union_left
    have hB : sector g i b ⊆ TwoD.J.patchSites g f i :=
      Finset.inter_subset_left.trans Finset.subset_union_left
    have hC : centralSites g i ⊆ TwoD.J.patchSites g f i :=
      Finset.sdiff_subset.trans Finset.subset_union_left
    rw [undo_square hl hc ht]
    exact support_amp (supported_mono hB hl.back) (support_amp
      (sup_mul (supported_mono (Finset.union_subset hB hC) h₂)
        (supported_mono hA (sup_mul (sup_star hl.fa) hl.ga)))
      (support_amp (supported_mono hB hl.fb) (square_on
        (supported_mono Finset.sdiff_subset ht.disjoint))))

end TwoD.X
