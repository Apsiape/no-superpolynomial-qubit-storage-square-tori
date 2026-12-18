import LaneB.Displayed
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
attribute [local irreducible] TwoD.J.members
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}

variable {δ : ℝ} {A : Table e n}

def adjacent (f : TwoD.J.Frame e n) (hn : 100 ∣ n) (δ : ℝ) (A : Table e n)
    (p : Finset (GroupIdx n)) (j : JointIdx n) (a : GroupIdx n) :=
  ((Finset.univ.erase a).toList.map (factorCell f hn δ A p j)).prod

theorem univ_cons_perm {I : Type} [Fintype I] [DecidableEq I] (a : I) :
    Finset.univ.toList.Perm (a :: (Finset.univ.erase a).toList) := by
  refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
    (List.nodup_cons.mpr ⟨by simp,Finset.nodup_toList _⟩)).mpr ?_
  intro x
  by_cases h : x = a <;> simp [h]

theorem display_split (hr : Realized g f hn δ A) (p : Finset (GroupIdx n))
    (j : JointIdx n) (a : GroupIdx n) :
    displayState f hn δ A p j =
      amp (drawn e false ∅ f.K) (outputCell f hn δ A p j a * adjacent f hn δ A p j a) := by
  obtain ⟨_,_,he⟩ := hr.exterior
  let Y := factorCell f hn δ A p j
  have hc (i k) : Commute (Y i) (Y k) := by
    by_cases h : i = k
    · rw [h]
    exact (supported_prod _ _ _ _ (cell_pos hr p j i).2 (cell_pos hr p j k).2).2
      (disjoint_blocks he hn i k h)
  let _ := config_ne e
  have hx : (Fintype.card (Config e) : ℝ) ≠ 0 := by positivity
  rw [displayState,product_perm hc (univ_cons_perm a),List.map_cons,List.prod_cons]
  change _ • amp _ (factorCell f hn δ A p j a * adjacent f hn δ A p j a) = _
  rw [factorCell,smul_mul_assoc,amp_scalar,smul_smul,inv_mul_cancel₀ hx,one_smul]

theorem adjacent_ext {p q : Finset (GroupIdx n)} {j k : JointIdx n} {a : GroupIdx n}
    (hp : ∀ i, i ≠ a → (i ∈ p ↔ i ∈ q))
    (hj : ∀ i, i ≠ a → j.1 i = k.1 i ∧ j.2 i = k.2 i) :
    adjacent f hn δ A p j a = adjacent f hn δ A q k a := by
  apply congrArg List.prod
  apply List.map_congr_left
  intro i hi
  have h := (Finset.mem_erase.mp (Finset.mem_toList.mp hi)).1
  simp only [factorCell,outputCell,hp i h,(hj i h).1,(hj i h).2]

theorem adjacent_support (hr : Realized g f hn δ A) (p : Finset (GroupIdx n))
    (j : JointIdx n) (a : GroupIdx n) :
    Supported (doubled e) (layers (region g hn a))ᶜ (adjacent f hn δ A p j a) := by
  obtain ⟨_,_,he⟩ := hr.exterior
  have h := combined_pos (disjoint_blocks he hn) (fun i => (cell_pos hr p j i).2)
    (fun i => (cell_pos hr p j i).1) (Finset.univ.erase a).toList
  refine supported_mono ?_ h.2
  intro x hx
  obtain ⟨b,hb,hx⟩ := Finset.mem_biUnion.mp hx
  rw [Finset.toList_toFinset] at hb
  exact Finset.mem_compl.mpr fun hx' => Finset.disjoint_left.mp
    (disjoint_blocks he hn b a (Finset.mem_erase.mp hb).1) hx (layers_block g f hn a hx')

theorem frame_external (hr : Realized g f hn δ A) (a : GroupIdx n) :
    Supported (doubled e) (layers (region g hn a))ᶜ (drawn e false ∅ f.K) := by
  obtain ⟨_,_,he⟩ := hr.exterior
  exact external_draw (supported_mono (compl_le_compl (region_all g hn a)) he.external)


end TwoD.B
