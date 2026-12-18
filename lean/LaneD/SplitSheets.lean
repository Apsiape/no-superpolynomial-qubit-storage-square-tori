import LaneD.JointRow
import LaneJ.Slots
import LaneB.Auxiliary
import LaneB.IslandCoordinates
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

open TwoD.J
attribute [local irreducible] TwoD.J.members
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}
variable {δ : ℝ} {A : Table e n}

def leg (b : Bool) (X : Op ι) : Op (ι × ι) :=
  if b then external ι X else liftR ι X

def readLeg (b : Bool) (X : Op (ι × κ)) := amplify (leg b) X

theorem basis_trace_eq (q : ι ≃ κ) (X : Op κ) : trace (inBasis q X) = trace X :=
  q.sum_comp (fun i => X i i)

theorem basis_dual (q : ι ≃ κ) (X : Op κ) (Y : Op ι) :
    trace (inBasis q X * Y) = trace (X * inBasis q.symm Y) := by
  rw [← basis_trace_eq q (X * _),inBasis_mul,inBasis_back]

theorem basis_ref {τ : Type} [Fintype τ] [DecidableEq τ] (q : ι ≃ κ) (X : Op (κ × τ)) :
    inBasis (q.prodCongr (Equiv.refl τ)) X = amplify (inBasis q) X := rfl

def routeFirst (g : Mesh L n h) := tape g false ∩ (interiors g)ᶜ

def splitSheets (g : Mesh L n h) (e : Sites (Torus L)) := splitCfg e true (routeFirst g)

theorem split_first {l : Finset (Torus n)} {X : Alg e} (hx : Supported e (survives g false l) X) :
    inBasis (splitSheets g e) (leg false X) = drawn e false (interiors g) X := by
  change (liftR (Config e) X).submatrix (splitCfg e true _) (splitCfg e true _) = _
  rw [← drawn_mat]
  refine drawn_congr (fun x hx' => ?_) hx
  have ht : x ∉ tape g false := fun h => Finset.mem_compl.mp hx' (Finset.mem_union_left _ h)
  simp [route,routeFirst,ht]

theorem split_second {l : Finset (Torus n)} {X : Alg e} (hx : Supported e (survives g true l) X) :
    inBasis (splitSheets g e) (leg true X) = drawn e true (interiors g) X := by
  have hr (x) : route true (routeFirst g)ᶜ x = otherRoute true (routeFirst g) x := by
    by_cases h : x ∈ routeFirst g <;> simp [route,otherRoute,h]
  have hh (x) : otherRoute true (routeFirst g)ᶜ x = route true (routeFirst g) x := by
    by_cases h : x ∈ routeFirst g <;> simp [route,otherRoute,h]
  have he : inBasis (splitSheets g e) (leg true X) = drawn e true (routeFirst g)ᶜ X := by
    rw [drawn_mat]
    ext i j
    change (1 : Op (Config e)) ((splitSheets g e i).1) ((splitSheets g e j).1) *
      X ((splitSheets g e i).2) ((splitSheets g e j).2) =
      X ((splitCfg e true (routeFirst g)ᶜ i).1) ((splitCfg e true (routeFirst g)ᶜ j).1) *
      (1 : Op (Config e)) ((splitCfg e true (routeFirst g)ᶜ i).2) ((splitCfg e true (routeFirst g)ᶜ j).2)
    have hx1 (a : Config (doubled e)) :
        ((splitCfg e true (routeFirst g)ᶜ) a).1 = (splitSheets g e a).2 := by
      funext x
      exact eq_of_heq (value_heq a (hr x))
    have hx2 (a : Config (doubled e)) :
        ((splitCfg e true (routeFirst g)ᶜ) a).2 = (splitSheets g e a).1 := by
      funext x
      exact eq_of_heq (value_heq a (hh x))
    rw [hx1,hx1,hx2,hx2,mul_comm]
  rw [he]
  refine drawn_congr (fun x hx' => ?_) hx
  have ht : x ∉ tape g true := fun h => Finset.mem_compl.mp hx' (Finset.mem_union_left _ h)
  rcases tape_or_vertex g x with h|h|h
  · simp [route,routeFirst,h]
  · exact (ht h).elim
  · simp [route,routeFirst,h]

theorem split_read {l : Finset (Torus n)} {b : Bool} {X : Op (Config e × κ)}
    (hx : OnSites (survives g b l) X) :
    inBasis ((splitSheets g e).prodCongr (Equiv.refl κ)) (readLeg b X) =
      drawRef b (interiors g) X := by
  apply block_ext
  intro i j
  cases b
  · exact split_first (hx i j)
  · exact split_second (hx i j)

end TwoD.D
