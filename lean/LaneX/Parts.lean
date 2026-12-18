import LaneX.Ends
import LaneX.Isolate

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


open TwoD.J (Axes sideCollar chart tape posSquare inner outer slab)
set_option maxHeartbeats 700000
variable {a b s t v w : Finset (Torus L)} {P : Alg (doubled e)} {R : Five e}
variable {i : Torus n} {f : TwoD.J.Frame e n} {l : Bool} {u k : ℕ} {p : ℝ → ℝ}

/- The two ends have the same algebraic assertions. Their quantitative
   bounds may differ, since only the right exit is traced out. -/
structure Shape (e : Sites (Torus L)) (a b s t v : Finset (Torus L)) (R : Five e) : Prop where
  sa : s ⊆ a
  tb : t ⊆ b
  sep : Disjoint a b
  ga : Supported e (sᶜ ∩ a) R.ga
  gb : Supported e (a ∪ t)ᶜ R.gb
  ha : Supported e (a ∩ v) R.ha
  hb : Supported e (b ∩ v) R.hb
  clean : Supported e ((s ∪ t) ∪ v)ᶜ R.clean

theorem shape_front (hR : Shape e a b s t v R) :
    Supported e sᶜ R.hb ∧ Supported e (s ∪ t)ᶜ R.clean ∧ Supported e sᶜ (frontB R) ∧
      Supported e (s ∪ t)ᶜ R.gb ∧ Commute R.hb R.clean := by
  have hw := inside_compl (hR.sep.symm.mono Finset.inter_subset_left hR.sa) hR.hb
  have hd : Supported e (s ∪ t)ᶜ R.clean :=
    supported_mono (Finset.compl_subset_compl.mpr Finset.subset_union_left) hR.clean
  have hd' := supported_mono (Finset.compl_subset_compl.mpr
    (show s ⊆ s ∪ t from Finset.subset_union_left)) hd
  exact ⟨hw,hd,square_on (sup_mul hw hd'),
    supported_mono (Finset.compl_subset_compl.mpr (Finset.union_subset_union hR.sa
      (Finset.Subset.refl _))) hR.gb,commute_of hR.hb hR.clean
      (disjoint_compl_right.mono_left (Finset.inter_subset_right.trans Finset.subset_union_right))⟩

theorem shape_sites (hR : Shape e a b s t v R) (hp : Cup e s P) :
    Supported e (s ∪ aᶜ) (datum a P R) ∧ Supported e ((s ∪ t)ᶜ ∪ v) (datum a P R) := by
  rw [datum_eq]
  have hx := square_on (sup_mul (supported_mono Finset.subset_union_left hR.ga)
    (supported_mono Finset.subset_union_right hR.ha))
  have hy := square_on (sup_mul (supported_mono Finset.subset_union_left hR.hb)
    (supported_mono Finset.subset_union_right hR.clean))
  have hd : Disjoint ((b ∩ v) ∪ ((s ∪ t) ∪ v)ᶜ) s :=
    Finset.disjoint_union_left.mpr ⟨hR.sep.symm.mono Finset.inter_subset_left hR.sa,
      disjoint_compl_left.mono_right (Finset.subset_union_left.trans Finset.subset_union_left)⟩
  have hm := merge_support hp hx hy hd a
  constructor
  · apply support_amp
    · exact supported_mono ((Finset.compl_subset_compl.mpr
        Finset.subset_union_left).trans Finset.subset_union_right) hR.gb
    · exact supported_mono (Finset.union_subset_union Finset.inter_subset_left
        (fun _ h => Finset.mem_compl.mpr (Finset.mem_sdiff.mp h).2)) hm
  · refine support_amp (supported_mono Finset.subset_union_left (shape_front hR).2.2.2.1)
      (supported_mono ?_ hm)
    intro x h
    simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_compl,Finset.mem_sdiff] at h ⊢
    tauto

theorem shape_test {c : Bool} (hR : Shape e a b s t v R) (hp : Cup e s P)
    (hs : s ⊆ tape g (!c)) (ht : t ⊆ tape g c)
    (h₁ : Growth (chart g f i) p R.ha) (h₂ : Growth (chart g f i) p R.hb) (hr : 2*p 1 ≤ H) :
    Verify g f i (s ∪ t) H (datum a P R) := by
  obtain ⟨hw,hd,_,hk,hc⟩ := shape_front hR
  exact pair_verify hp hR.sa (hR.sep.symm.mono_left hR.tb) hs ht
    (supported_mono Finset.inter_subset_left hR.ga) hk hd hw hc h₁ h₂ hr

theorem shape_combine {T : Five e} (hR : Shape e a b s t v R) (hT : Shape e a b s t w T)
    (h₁ : Supported e ((s ∪ t) ∪ (v ∪ w))ᶜ R.clean)
    (h₂ : Supported e ((s ∪ t) ∪ (v ∪ w))ᶜ T.clean) :
    Shape e a b s t (v ∪ w) (times R T) := by
  have ho {x : Finset (Torus L)} {X Y : Alg e} (hx : Supported e (x ∩ v) X)
      (hy : Supported e (x ∩ w) Y) : Supported e (x ∩ (v ∪ w)) (X*Y) := by
    rw [Finset.inter_union_distrib_left]
    exact (supported_prod _ _ _ _ hx hy).1
  exact ⟨hR.sa,hR.tb,hR.sep,sup_mul hR.ga hT.ga,sup_mul hR.gb hT.gb,ho hR.ha hT.ha,
    ho hR.hb hT.hb,sup_mul h₁ h₂⟩

structure Paid (C D : ℝ) (R : Five e) : Prop where
  ga : Controlled C R.ga
  gb : Controlled (C+C) R.gb
  ha : Controlled C R.ha
  hb : Controlled C R.hb
  clean : Controlled D R.clean

theorem shape_cost (hR : Shape e a b s t v R) (hp : Cup e s P) (hr : Paid C Q R) :
    Window (10*C + 2*Q) (datum a P R) 1 := by
  obtain ⟨hw,hd,_⟩ := shape_front hR
  have ht := supported_mono (Finset.compl_subset_compl.mpr
    (show s ⊆ s ∪ t from Finset.subset_union_left)) hd
  rw [show 10*C + 2*Q = 2*(C+C) + 2*(C+Q) + 2*(C+C) by ring]
  exact paired_window hp hw ht a (controlled_mul hr.ga hr.ha) (controlled_mul hr.hb hr.clean) hr.gb

theorem cap_cost (hh : 0 < h) (E : ℝ → ℝ) (J : ℝ) (z : ℕ)
    (hr : 24*fuel E J z+48 ≤ H) :
    2*(10*reserve E J z h + 2*(reserve E J z h + 12*h)) ≤ H*(h:ℝ)^2 := by
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  unfold reserve
  nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg (h:ℝ))]

theorem bank_collar (a : Axes S) (u k : ℕ) (l : Bool) :
    sideCollar a u k l ⊆ bank a u l := by
  intro x hx
  obtain ⟨hs,h₁,_⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1,?_⟩
  cases l <;> simp at h₁ ⊢ <;> omega

def dry (a : Axes S) (u k : ℕ) (l : Bool) := if l then inner a u k else outer a u k

theorem bank_dry (a : Axes S) (u k : ℕ) (l : Bool) :
    dry a u k l ⊆ bank a u l ∧ dry a u k l ⊆ inner a u k ∪ outer a u k := by
  constructor
  · intro x hx
    cases l <;> simp [dry,bank,TwoD.J.inner,outer] at hx ⊢ <;> exact ⟨hx.1,by omega⟩
  · cases l
    · exact Finset.subset_union_right
    · exact Finset.subset_union_left

theorem collar_slab (a : Axes S) (u k : ℕ) (l : Bool) : sideCollar a u k l ⊆ slab a u k 2 :=
  Finset.filter_subset _ _

theorem ribbon_slab (a : Axes S) (u k : ℕ) (b : Bool) (v : Finset S) :
    ribbon a u k b v ⊆ slab a u k 2 :=
  (ribbon_middle ..).trans (middle_slab ..)

end TwoD.X
