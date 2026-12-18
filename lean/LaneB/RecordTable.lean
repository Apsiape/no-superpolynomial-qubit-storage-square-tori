import LaneB.RecordPair
import LaneB.Install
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

variable {P : Torus n → Bool → Alg (doubled e)} {is : List (Torus n)}

def routedTable (g : Mesh L n h) (f : TwoD.J.Frame e n) (P : Torus n → Bool → Alg (doubled e))
    (is : List (Torus n)) (b : Bool) :=
  let s := holes g is.toFinset
  localJoint (viewSites g s (!b)) (viewSites g s b) (rowLost g f s)
    (rowBase g f s b) (rowBase g f s (!b)) (recordCharge P b) (recordCharge P (!b)) is

theorem routed_flip (g : Mesh L n h) (f : TwoD.J.Frame e n) (P : Torus n → Bool → Alg (doubled e))
    (is : List (Torus n)) (b : Bool) (i j : Fin (is.length+1)) :
    registers b (routedTable g f P is false) i j = routedTable g f P is b i j := by
  cases b
  · rfl
  · exact local_transpose _ _ _ _ _ _ _ _ _ _

theorem row_draw {I : Type} (l : List I) (X : I → Alg e) (b : Bool) (s : Finset (Torus L)) :
    (l.map (fun i => drawn e b s (X i))).prod = drawn e b s (l.map X).prod := by
  induction l with
  | nil => exact (map_one (install e b s)).symm
  | cons a l ih =>
    rw [List.map_cons,List.prod_cons,ih,List.map_cons,List.prod_cons,drawn_mul]

theorem routed_test (he : Exterior g W f C) (hp : ∀ i b, Protects g f i b ε η (P i b))
    (hs : is.Nodup) (hε : 0 ≤ ε) (hη : 0 ≤ η) (hε' : price is.length*ε ≤ 1)
    (hη' : price is.length*η ≤ 1) (b : Bool) (i : Fin (is.length+1)) {l : Finset (Torus n)}
    (hl : ∀ j, is[i.val]? = some j → j ∈ l)
    {T : Alg e} (ht : Supported e (retained g b (holes g is.toFinset) l) T) :
    let s := holes g is.toFinset
    boundedRel (cost (price is.length*ε) is.length)
      (∑ j, quad (registers b (routedTable g f P is false) i j) (drawn e b s T))
      (unitWeight is.length * quad (drawn e b s (is.map f.patch).prod) (drawn e b s T)) := by
  dsimp only
  simp_rw [routed_flip]
  rw [← row_draw]
  refine row_test (record_separate he hs)
    (fun j hj => record_pair he (List.mem_toFinset.mpr hj) hp b)
    hε hη hη' hε' i (fun j hj => patch_draw_support he (List.mem_toFinset.mpr hj) b)
    (fun _ _ => rfl) view_no_loss ?_ (drawn_support ht b _)
  intro j hj
  exact loss_keep he (List.mem_toFinset.mpr (List.mem_of_getElem? hj)) (hl j hj) b

theorem routed_pos (he : Exterior g W f C) (hp : ∀ i b, Protects g f i b ε η (P i b))
    (hs : is.Nodup) (hε : 0 ≤ ε) (hη : 0 ≤ η) (hε' : price is.length*ε ≤ 1)
    (hη' : price is.length*η ≤ 1) (i j : Fin (is.length+1)) :
    (routedTable g f P is false i j).PosSemidef ∧ Supported (doubled e)
      (is.toFinset.biUnion (outputSites g f)) (routedTable g f P is false i j) := by
  have hs' := record_separate he hs
  have h (k) (hk : k ∈ is) := record_pair he (List.mem_toFinset.mpr hk) hp false
  refine ⟨(local_positive hs' h hε hη hη' hε' i j).1,
    supported_mono ?_ (local_support hs' h hε hη hη' hε' i j)⟩
  intro x hx
  obtain ⟨a,ha,hx⟩ := (mem_footprint _ _ _).mp hx
  exact Finset.mem_biUnion.mpr ⟨a,List.mem_toFinset.mpr ha,hx⟩


end TwoD.B
