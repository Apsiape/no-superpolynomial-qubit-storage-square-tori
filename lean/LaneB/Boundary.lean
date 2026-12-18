import LaneB.Averages
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


theorem perimeter_entry (n : ℕ) (P : Fin n → Op ι →ₗ[ℂ] Op ι) (i : Fin n) (X : Op ι)
    (hc : ∀ j k, Commute (P j) (P k)) (hx : P i X = X) :
    (List.ofFn (fun j => (1 - P j))).prod X = 0 := by
  let D := fun j => 1 - P j
  have hd (j : Fin n) : Commute (D j) (D i) :=
    (Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hc j i))
  have e : D i X = 0 := by simp [D,hx]
  suffices ∀ l : List (Fin n), i ∈ l → (l.map D).prod X = 0 by
    simpa only [List.map_ofFn,Function.comp_def,id_eq,D] using
      this (List.ofFn id) (by simp)
  intro l hl
  induction l with
  | nil => simp at hl
  | cons j l ih =>
    rw [List.map_cons,List.prod_cons]
    rcases List.mem_cons.mp hl with h|h
    · subst j
      have g : Commute (D i) (l.map D).prod := by
        clear ih hl
        induction l with
        | nil => simp
        | cons k l ih =>
          rw [List.map_cons,List.prod_cons]
          exact (hd k).symm.mul_right ih
      rw [g.eq,Module.End.mul_apply,e,map_zero]
    · rw [Module.End.mul_apply,ih h,map_zero]

theorem exterior_entry (ε : ℝ) (A B : Op ι) (P : Op ι →ₗ[ℝ] Op κ)
    (hp : ∀ X, X.PosSemidef → (P X).PosSemidef) (h : Close ε A B) :
    Close ε (P A) (P B) := by
  have hm {X Y : Op ι} (g : lePSD X Y) : lePSD (P X) (P Y) := by
    unfold lePSD at *
    rw [← map_sub]
    exact hp _ g
  simpa only [Close,map_smul] using And.intro (hm h.1) (hm h.2)

variable {τ : Type} [DecidableEq τ]

def boundaryDiff (d : Sites S) (s : Finset S) := (1 : Alg d →L[ℂ] Alg d) - projectOnto d sᶜ

theorem diff_apply (s : Finset S) (X : Alg d) :
    boundaryDiff d s X = X - averageOut s X := by
  change X - averageOut sᶜᶜ X = _
  rw [compl_compl]

theorem diff_comm (d : Sites S) (s t : Finset S) :
    Commute (boundaryDiff d s) (boundaryDiff d t) := by
  show _ * _ = _ * _
  ext1 X
  change boundaryDiff d s (boundaryDiff d t X) = boundaryDiff d t (boundaryDiff d s X)
  simp only [diff_apply,avg_sub,avg_comm s t]
  abel

def marked (d : Sites S) (E : τ → Finset S) (I : Finset τ) :=
  I.noncommProd (fun i => boundaryDiff d (E i)) (fun _ _ _ _ _ => diff_comm _ _ _)

theorem marked_empty (E : τ → Finset S) (X : Alg d) : marked d E ∅ X = X := by
  erw [marked,Finset.noncommProd_empty]; rfl

theorem marked_add (E : τ → Finset S) {i : τ} {I : Finset τ} (h : i ∉ I) (X : Alg d) :
    marked d E (insert i I) X = boundaryDiff d (E i) (marked d E I X) := by
  unfold marked
  erw [Finset.noncommProd_insert_of_notMem _ _ _ _ h]
  rfl

theorem marked_last (E : τ → Finset S) {i : τ} {I : Finset τ} (h : i ∉ I) (X : Alg d) :
    marked d E (insert i I) X = marked d E I (boundaryDiff d (E i) X) := by
  unfold marked
  erw [Finset.noncommProd_insert_of_notMem' _ _ _ _ h]
  rfl

theorem marked_zero (E : τ → Finset S) {i : τ} {I : Finset τ} (h : i ∈ I)
    {X : Alg d} (hx : Supported d (E i)ᶜ X) : marked d E I X = 0 := by
  have e := marked_last E (Finset.notMem_erase i I) X
  rw [Finset.insert_erase h,diff_apply,avg_fixed hx,sub_self,map_zero] at e
  exact e

theorem marked_norm (E : τ → Finset S) (I : Finset τ) (X : Alg d) :
    ‖marked d E I X‖ ≤ 2^I.card * ‖X‖ := by
  induction I using Finset.induction_on with
  | empty => simp [marked_empty]
  | @insert i I hi ih =>
    rw [marked_add E hi,diff_apply,Finset.card_insert_of_notMem hi,pow_succ]
    exact (norm_sub_le _ _).trans (by linarith [avg_norm (E i) (marked d E I X)])


end TwoD.B
