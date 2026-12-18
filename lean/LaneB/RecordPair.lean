import LaneB.RecordPatch
import LaneB.TestRow
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}

variable {W : Alg e} {C ε η : ℝ} {s : Finset (Torus L)}

def recordCharge (P : Torus n → Bool → Alg (doubled e)) (b : Bool) (i : Torus n) :=
  (Fintype.card (Config e) : ℝ) • P i b

theorem record_pair (he : Exterior g W f C) {I : Finset (Torus n)} {i : Torus n} (hi : i ∈ I)
    {P : Torus n → Bool → Alg (doubled e)} (hp : ∀ i b, Protects g f i b ε η (P i b)) (b : Bool) :
    PatchPair (outputSites g f i) (viewSites g (holes g I) b) (viewSites g (holes g I) (!b))
      ε η (rowLost g f (holes g I) i) (rowBase g f (holes g I) b i) (rowBase g f (holes g I) (!b) i)
      (recordCharge P b i) (recordCharge P (!b) i) := by
  have hx (c : Bool) : 0 ≤ drawn e c (holes g I) (f.patch i) := by
    rw [drawn_pad]
    exact ((padded_positive (he.positive i) c _).smul (Nat.cast_nonneg _)).nonneg
  refine ⟨keep_restrict _ (patch_draw_support he hi _),keep_restrict _ (patch_draw_support he hi _),
    sup_smul _ (hp i b).2.1,sup_smul _ (hp i (!b)).2.1,
    keep_nn _ (hx b),keep_nn _ (hx (!b)),((hp i b).1.smul (Nat.cast_nonneg _)).nonneg,
    ((hp i (!b)).1.smul (Nat.cast_nonneg _)).nonneg,keep_idem _ _,keep_idem _ _,
    row_lost he _ _ _,?_,?_,?_,?_,?_⟩
  · simpa only [Bool.not_not] using row_lost he (holes g I) (!b) i
  · simpa only [ite_true,recordCharge] using row_close he hi (hp i b) b
  · have h := row_close he hi (hp i b) (!b)
    rw [ite_eq_right (by cases b <;> decide)] at h
    exact h
  · have h := row_close he hi (hp i (!b)) b
    rw [ite_eq_right (by cases b <;> decide)] at h
    exact h
  · simpa only [ite_true,recordCharge] using row_close he hi (hp i (!b)) (!b)

theorem loss_keep (he : Exterior g W f C) {I l : Finset (Torus n)} {i : Torus n}
    (hi : i ∈ I) (hl : i ∈ l) (b : Bool) :
    let s := chosen b (holes g I) (retained g b (holes g I) l)
    keep (doubled e) s (rowLost g f (holes g I) i) =
      keep (doubled e) s (rowBase g f (holes g I) b i) := by
  dsimp only
  have hs : Supported (doubled e) (outputSites g f i) (rowBase g f (holes g I) b i) :=
    keep_restrict _ (patch_draw_support he hi _)
  rw [← row_lost he _ b,keep_inter]
  apply keep_trim hs
  rw [← Finset.inter_assoc,Finset.inter_eq_left.mpr (loss_subset he hi hl)]

theorem record_separate (he : Exterior g W f C) {is : List (Torus n)} (h : is.Nodup) :
    is.Pairwise fun i j => Disjoint (outputSites g f i) (outputSites g f j) :=
  h.pairwise_of_forall_ne fun i _ j _ hij => Finset.disjoint_left.mpr fun _ hx hy =>
    Finset.disjoint_left.mp (he.separate i j hij) (out_patch hx) (out_patch hy)


end TwoD.B
