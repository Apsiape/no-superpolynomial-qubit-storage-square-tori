import LaneX.Exhibit
import LaneX.Reorder
import LaneX.Faith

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


open TwoD.J (JointSpace chart BandModel VisibleOp Dl Dr onSheet legZ confined rotation
  Marginals fillExit fourChoices)
set_option maxHeartbeats 780000
variable {Z Y : Finset (Torus L)} {A V X W D : Alg e} {K : Interaction e}
variable {i : Torus n} {f : TwoD.J.Frame e n} {b : Bool} {u k : ℕ}

def visible (hd : Disjoint Z Y) (A V : Alg e) : TwoD.J.Visible :=
  ⟨sizeOfPart e (Z ∪ Y)ᶜ,sizeOfPart e Z,sizeOfPart e Y,encodeOp hd A,encodeOp hd V⟩

def model (hd : Disjoint Z Y) (A V : Alg e) (K : Interaction e) (X W : Alg e) :
    BandModel e Z (visible hd A V) where
  coord := partLabel e Z
  interaction := K
  K := middleOp Z (energy K)
  entrance := entranceOp Z Y X
  exit := exitOp Z Y W

theorem model_left (hd : Disjoint Z Y) (A V : Alg e) (K : Interaction e)
    (hx : Supported e Yᶜ X) (W : Alg e) :
    Dl (model hd A V K X W) = encodeOp hd X := (entrance_eq hd hx).symm

theorem model_right (hd : Disjoint Z Y) (A V : Alg e) (K : Interaction e)
    (X : Alg e) (hw : Supported e (Z ∪ Y) W) :
    Dr (model hd A V K X W) = encodeOp hd W := by
  ext i j
  exact (exit_eq hd hw i j).symm

theorem model_leg (hd : Disjoint Z Y) (A V : Alg e) (K : Interaction e) (X W : Alg e)
    (U : Op (Label e Z)) :
    legZ (visible hd A V) U = encodeOp hd (onSheet (model hd A V K X W) U) :=
  (encode_middle hd U).symm

theorem model_confined (hd : Disjoint Z Y) (A V : Alg e) (K : Interaction e) (X W : Alg e)
    {v : Finset (Torus L)} (hD : Supported e (Zᶜ ∪ v) D) :
    confined (model hd A V K X W) (encodeOp hd D) v := by
  intro U hu
  have hz : Supported e Z (onSheet (model hd A V K X W) U) := ⟨_,rfl⟩
  have hc := commute_of hD (keep_both hz hu) (Finset.disjoint_union_left.mpr
    ⟨disjoint_compl_left.mono_right Finset.inter_subset_left,
      disjoint_compl_right.mono_right Finset.inter_subset_right⟩)
  rw [model_leg hd A V K X W U]
  have he {D T : Alg e} (h : Commute D T) : Commute (encodeOp hd D) (encodeOp hd T) := by
    rw [Commute,SemiconjBy,← encode_mul,← encode_mul,h.eq]
  exact he hc

theorem model_marginals (hd : Disjoint Z Y) {T : TwoD.J.Trial e} {M : TwoD.J.Auxiliary e}
    (htest : RawTests h u T M D A V) :
    Marginals h u T M D (visible hd A V) :=
  fun ε x he he' hx ht => order_bridge.mpr (basis_band (split3 e hd) (htest ε x he he' hx ht))

theorem model_check (hd : Disjoint Z Y) (A V : Alg e) (K : Interaction e) (X W : Alg e)
    (ht : Verify g f i Z H D) (x : Torus L) (j : ℕ) (l : Bool) (U : Op (Label e Z))
    (hu : rotation U) (hs : Supported e (TwoD.J.atSite (chart g f i) x j ∩ TwoD.J.tape g l)
      (onSheet (model hd A V K X W) U)) :
    Window (H*((j:ℝ)+1)) (amp (legZ (visible hd A V) U) (encodeOp hd D)) (encodeOp hd D) := by
  have hz : Supported e Z (onSheet (model hd A V K X W) U) := ⟨_,rfl⟩
  rw [model_leg hd A V K X W U]
  have hh := ht x j l _ (middle_rot hd (X := U) hu) hz hs
  have he {S T : Alg e} (hh : Window (H*((j:ℝ)+1)) (amp S T) T) :
      Window (H*((j:ℝ)+1)) (amp (encodeOp hd S) (encodeOp hd T)) (encodeOp hd T) := by
    rw [← encode_amp]
    exact basis_window (split3 e hd) hh
  exact he hh

theorem refill_test (S : Op ι) (D : Op (ι × κ)) (r : ℝ)
    (h : Window r (amp (liftR κ S) D) D) :
    Window r (amp (liftR κ S) (refill D)) (refill D) := by
  rw [← refill_amp]
  exact refill_order h

theorem case_tests {v : TwoD.J.Visible} (m : BandModel e Z v) (U : Op (Fin v.z)) (r : ℝ)
    (h₁ : Window r (amp (legZ v U) (Dl m * Dr m)) (Dl m * Dr m))
    (h₂ : Window r (amp (legZ v U) (Dr m)) (Dr m))
    {D : VisibleOp v} (hD : fourChoices m D) : Window r (amp (legZ v U) D) D := by
  have step (T : VisibleOp v) (h : Window r (amp (legZ v U) T) T) :
      Window r (amp (legZ v U) (fillExit v T)) (fillExit v T) :=
    refill_test ((1 : Op (Fin v.j)) ⊗ₖ U) T r h
  rcases hD with rfl|rfl|rfl|rfl
  · exact h₁
  · have he : fillExit v (Dl m * Dr m) = Dl m * fillExit v (Dr m) := refill_left m.entrance (Dr m)
    rw [← he]
    exact step _ h₁
  · exact h₂
  · exact step _ h₂

theorem verify_four (hd : Disjoint Z Y) (A : Alg e)
    (hr : RawBand g f i u k Z Y H K X W V) :
    TwoD.J.unitTests g (chart g f i) H (model hd A V K X W) := by
  intro D hD x j l U hu hs
  let m := model hd A V K X W
  have h₁ := model_check hd A V K X W hr.both x j l U hu hs
  have h₂ := model_check hd A V K X W hr.one x j l U hu hs
  rw [encode_mul,← model_left hd A V K hr.left.1 W,← model_right hd A V K X hr.right.1] at h₁
  rw [← model_right hd A V K X hr.right.1] at h₂
  apply order_bridge.mpr
  rw [neg_mul]
  exact case_tests m U _ h₁ h₂ hD

end TwoD.X
