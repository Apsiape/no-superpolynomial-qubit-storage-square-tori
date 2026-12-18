import LaneX.Access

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


open TwoD.J (quad)
set_option maxHeartbeats 280000
variable {Z Y : Finset (Torus L)} {P : Alg (doubled e)}

abbrev Side (e : Sites (Torus L)) (Z Y : Finset (Torus L)) := Config e × Label e (Z ∪ Y)ᶜ
abbrev Stacked (e : Sites (Torus L)) (Z Y : Finset (Torus L)) :=
  (Side e Z Y × Label e Z) × Label e Y

def pack (e : Sites (Torus L)) (hd : Disjoint Z Y) :=
  lineUp (Config e) (Label e (Z ∪ Y)ᶜ) (Label e Z) (Label e Y)
def stack (e : Sites (Torus L)) (hd : Disjoint Z Y) := (pack e hd).trans (files e hd)
def fixedSide (e : Sites (Torus L)) (hd : Disjoint Z Y) (x : Side e Z Y) :=
  stack e hd ((x,basePt e Z),basePt e Y)

theorem stack_equal (hd : Disjoint Z Y) (x y : Stacked e Z Y) :
    (∀ i ∉ (original (Z ∪ Y))ᶜ, stack e hd x i = stack e hd y i) ↔ x.1.2 = y.1.2 ∧ x.2 = y.2 := by
  have he := atZY_eq hd (pack e hd x).2 (pack e hd y).2
  change _ ↔ (pack e hd x).2.1.2 = (pack e hd y).2.1.2 ∧ (pack e hd x).2.2 = (pack e hd y).2.2
  rw [← he]
  simp only [Finset.mem_compl,not_not]
  constructor
  · intro h i hi
    have ht := h (false,i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,hi⟩)
    exact (files_face hd (pack e hd x) i).symm.trans
      (ht.trans (files_face hd (pack e hd y) i))
  · intro h
    rintro ⟨c,i⟩ hi
    obtain ⟨he,hi⟩ := (Finset.mem_filter.mp hi).2
    change c = false at he
    subst c
    exact (files_face hd (pack e hd x) i).trans
      ((h i hi).trans (files_face hd (pack e hd y) i).symm)

theorem fixed_equal (hd : Disjoint Z Y) (x : Stacked e Z Y) :
    restrictCfg (original (Z ∪ Y))ᶜ (stack e hd x) =
      restrictCfg (original (Z ∪ Y))ᶜ (fixedSide e hd x.1.1) := by
  rw [← restrict_eq]
  let y : Stacked e Z Y := ((x.1.1,basePt e Z),basePt e Y)
  have h := (atJ_eq (pack e hd x).2 (pack e hd y).2).mpr rfl
  rintro ⟨b,i⟩ hi
  cases b
  · have hi' : i ∈ (Z ∪ Y)ᶜ := by simpa [original] using hi
    exact (files_face hd (pack e hd x) i).trans
      ((h i hi').trans (files_face hd (pack e hd y) i).symm)
  · exact (files_back hd (pack e hd x) i).trans (files_back hd (pack e hd y) i).symm

theorem stored (hd : Disjoint Z Y) (hp : Supported (doubled e) (original (Z ∪ Y))ᶜ P) :
    ∃ Q : Op (Side e Z Y), inBasis (pack e hd) (inBasis (files e hd) P) =
      liftR (Label e Y) (liftR (Label e Z) Q) := by
  obtain ⟨B,rfl⟩ := hp
  let q := fun x => restrictCfg (original (Z ∪ Y))ᶜ (fixedSide e hd x)
  refine ⟨B.submatrix q q,?_⟩
  ext x y
  change embed _ _ B (stack e hd x) (stack e hd y) = _
  simp only [embed_out,stack_equal hd,fixed_equal hd,liftR,kroneckerMap_apply,Matrix.one_apply,
    submatrix_apply,q]
  split_ifs <;> simp_all

theorem protect_stored (hd : Disjoint Z Y)
    {X X' : Op (Archive e Z Y)} (hX : oldPart X = oldPart X')
    {T : Alg (doubled e)} (ht : Supported (doubled e) (original (Z ∪ Y))ᶜ T) :
    quad X (inBasis (files e hd) T) = quad X' (inBasis (files e hd) T) := by
  obtain ⟨Q,hq⟩ := stored hd ht
  rw [← quad_basis (pack e hd) X,← quad_basis (pack e hd) X',hq]
  unfold pack
  rw [quad_old,quad_old,hX]

end TwoD.X
