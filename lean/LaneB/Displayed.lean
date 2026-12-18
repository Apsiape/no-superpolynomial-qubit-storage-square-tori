import LaneB.Access
import LaneB.LabelSum
import LaneB.BlockCalc
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}

abbrev Table (e : Sites (Torus L)) (n : ℕ) :=
  GroupIdx n → RecIdx → RecIdx → Alg (doubled e)

def outputCell (f : TwoD.J.Frame e n) (hn : 100 ∣ n) (δ : ℝ) (A : Table e n)
    (p : Finset (GroupIdx n)) (j : JointIdx n) (a : GroupIdx n) :=
  if a ∈ p then A a (j.1 a) (j.2 a)
  else (unitLaw δ (j.1 a)*unitLaw δ (j.2 a)) • padded false ∅ (sourceBlock f hn a)

def factorCell (f : TwoD.J.Frame e n) (hn : 100 ∣ n) (δ : ℝ) (A : Table e n)
    (p : Finset (GroupIdx n)) (j : JointIdx n) (a : GroupIdx n) :=
  (Fintype.card (Config e) : ℝ) • outputCell f hn δ A p j a

def displayState (f : TwoD.J.Frame e n) (hn : 100 ∣ n) (δ : ℝ) (A : Table e n)
    (p : Finset (GroupIdx n)) (j : JointIdx n) :=
  (Fintype.card (Config e) : ℝ)⁻¹ • amp (drawn e false ∅ f.K)
    (Finset.univ.toList.map (factorCell f hn δ A p j)).prod

def putDisplay (g : Mesh L n h) (f : TwoD.J.Frame e n) (hn : 100 ∣ n) (δ : ℝ)
    (A : Table e n) : Display e g hn where
  state := displayState f hn δ A
  put := fun b p => install e b (moved g hn p)
  start := by
    ext T : 1
    have he : moved g hn ∅ = ∅ := by simp [moved,covered,holes]
    rw [he,install_apply,install_apply]
    exact drawn_congr (t := Finset.univ) (by simp [route]) (support_iff_miss.mpr (by simp))
  slots := fun b p l T ht => drawn_support ht _ _
  external := by
    intro b p a T ht
    rw [move_region,install_apply,install_apply]
    exact drawn_congr (fun x hx => by simp [route,Finset.mem_compl.mp hx]) ht

structure Realized (g : Mesh L n h) (f : TwoD.J.Frame e n) (hn : 100 ∣ n) (δ : ℝ) (A : Table e n) : Prop where
  exterior : ∃ W C, Exterior g W f C
  nonneg : 0 ≤ δ
  upper : δ ≤ 1
  blocks : ∀ a, ExactBlock g f hn a δ (A a)

variable {δ : ℝ} {A : Table e n}

theorem padded_false (s : Finset (Torus L)) (X : Alg e) :
    padded false ∅ X = padded false s X := by
  rw [padded,padded]
  congr 1
  exact drawn_congr (t := Finset.univ) (by simp [route]) (support_iff_miss.mpr (by simp))

theorem cell_pos (hr : Realized g f hn δ A) (p : Finset (GroupIdx n)) (j : JointIdx n) (a : GroupIdx n) :
    (factorCell f hn δ A p j a).PosSemidef ∧
    Supported (doubled e) (blockSites g f hn a) (factorCell f hn δ A p j a) := by
  have hh : (outputCell f hn δ A p j a).PosSemidef ∧
      Supported (doubled e) (blockSites g f hn a) (outputCell f hn δ A p j a) := by
    rw [outputCell]
    split
    · exact (hr.blocks a).1 _ _
    · obtain ⟨_,_,he⟩ := hr.exterior
      obtain ⟨hx,hs⟩ := block_source he hn a
      rw [padded_false (region g hn a)]
      exact ⟨(padded_positive hx _ _).smul
        (mul_nonneg (unit_nonneg hr.nonneg hr.upper _) (unit_nonneg hr.nonneg hr.upper _)),
        supported_scale (hs _) _⟩
  exact ⟨hh.1.smul (Nat.cast_nonneg _),supported_scale hh.2 _⟩

theorem display_positive (hr : Realized g f hn δ A) (p : Finset (GroupIdx n)) (j : JointIdx n) :
    ((putDisplay g f hn δ A).state p j).PosSemidef := by
  obtain ⟨_,_,he⟩ := hr.exterior
  have h := combined_pos (disjoint_blocks he hn)
    (fun i => (cell_pos hr p j i).2) (fun i => (cell_pos hr p j i).1) Finset.univ.toList
  exact (h.1.mul_mul_conjTranspose_same (drawn e false ∅ f.K)).smul (by positivity)


end TwoD.B
