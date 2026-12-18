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

theorem prod_smul_list {I : Type} (l : List I) (p : I → ℝ) (X : I → Op ι) :
    (l.map (fun i => p i • X i)).prod = (l.map p).prod • (l.map X).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.prod_cons,ih,smul_mul_assoc,mul_smul_comm,smul_smul]
    rfl

theorem drawn_product {I : Type} (l : List I) (X : I → Alg e) :
    (l.map (fun i => drawn e false ∅ (X i))).prod = drawn e false ∅ (l.map X).prod := by
  induction l with
  | nil => exact (map_one (install e false ∅)).symm
  | cons a l ih =>
    rw [List.map_cons,List.prod_cons,ih,List.map_cons,List.prod_cons,drawn_mul]

theorem initial_cell (f : TwoD.J.Frame e n) (hn : 100 ∣ n) (δ : ℝ) (A : Table e n) (j : JointIdx n) :
    factorCell f hn δ A ∅ j =
      fun a => (unitLaw δ (j.1 a)*unitLaw δ (j.2 a)) • drawn e false ∅ (sourceBlock f hn a) := by
  let _ := config_ne e
  have h : (Fintype.card (Config e) : ℝ) ≠ 0 := by positivity
  funext a
  rw [factorCell,outputCell,ite_eq_right (Finset.notMem_empty a),padded,smul_comm,smul_smul,smul_smul,mul_assoc,
    mul_inv_cancel₀ h,mul_one]

theorem initial_state (hr : Realized g f hn δ A) (j : JointIdx n) :
    displayState f hn δ A ∅ j = (law δ j.1 * law δ j.2) • padded false ∅ f.ω := by
  obtain ⟨_,_,he⟩ := hr.exterior
  rw [displayState,initial_cell,prod_smul_list,drawn_product,whole_product he,
    Finset.prod_map_toList,Finset.prod_mul_distrib]
  rw [padded,he.weight,drawn_mul,drawn_mul,drawn_adj,amp,mul_smul_comm,smul_mul_assoc,smul_comm]
  rfl

theorem initial_display (hr : Realized g f hn δ A) :
    Initial (putDisplay g f hn δ A) δ f.ω := by
  refine ⟨display_positive hr _,?_⟩
  intro b r Z
  have ht (t : RecordVec n) :
      quad ((putDisplay g f hn δ A).state ∅ (pairIdx b r t)) ((putDisplay g f hn δ A).put b ∅ Z) =
        law δ t * (law δ r * quad f.ω Z) := by
    have hs : drawn e b (moved g hn ∅) Z = drawn e false ∅ Z := by
      apply drawn_congr (t := Finset.univ) _ (support_iff_miss.mpr (by simp))
      simp [route,moved,covered,holes]
    change quad (displayState f hn δ A ∅ (pairIdx b r t)) (drawn e b (moved g hn ∅) Z) = _
    rw [hs,initial_state hr,quad_scale,quad_padded]
    cases b <;> simp only [pairIdx,Bool.false_eq_true,ite_false,ite_true] <;> ring
  unfold selected
  simp_rw [ht]
  rw [← Finset.sum_mul,joint_total,one_mul]


end TwoD.B
