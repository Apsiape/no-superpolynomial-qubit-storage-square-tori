import LaneJ.Records

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {R : Type} [Fintype R]

def MonotoneMap (P : Op ι →ₗ[ℝ] Op κ) :=
  ∀ A, A.PosSemidef → (P A).PosSemidef

theorem close_map {P : Op ι →ₗ[ℝ] Op κ} (hp : MonotoneMap P) {e : ℝ} {A B : Op ι}
    (h : Close e A B) : Close e (P A) (P B) := by
  unfold Close lePSD at *
  exact ⟨by simpa using hp _ h.1, by simpa using hp _ h.2⟩

theorem close_sum {e : ℝ} {A B : R → Op ι} (h : ∀ i, Close e (A i) (B i)) :
    Close e (∑ i, A i) (∑ i, B i) := by
  unfold Close lePSD at *
  simp only [Finset.smul_sum, ← Finset.sum_sub_distrib]
  exact ⟨Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun i _ => (h i).1.nonneg),
    Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun i _ => (h i).2.nonneg)⟩

def flagged (z : ℝ) (D V : Op ι) (S : R → R → Op ι)
    (U W : R → Op ι) : Option R → Option R → Op ι
  | some i, some j => flagQ z • S i j
  | some i, none => U i
  | none, some j => W j
  | none, none => remainder z D V

def marked (z : ℝ) (D : Op ι) (T : R → Op ι) : Option R → Op ι
  | some i => (1-4*z) • T i
  | none => (4*z) • D

theorem flag_row (z : ℝ) (hz : 0 ≤ z) (hs : z < 1/8) (D V : Op ι) (T H W : R → Op ι)
    (P : Op ι →ₗ[ℝ] Op ι) (S : R → R → Op ι)
    (hpd : P D = D) (hpv : P V = V)
    (ht : ∀ i, (T i).PosSemidef) (hh : ∀ i, Close z (H i) (T i))
    (hr : ∀ i, ∑ j, P (S i j) = H i) (hU : ∀ i, P (slack z (T i) (H i)) = slack z (T i) (H i))
    (hW : ∑ j, P (W j) = slack z D V) (i : Option R) :
    ∑ j, P (flagged z D V S (fun i => slack z (T i) (H i)) W i j) = marked z D T i := by
  rw [Fintype.sum_option]
  cases i with
  | none =>
    simp only [flagged, marked,hW,remainder,map_add,map_sub,map_smul,hpd,hpv]
    unfold slack
    module
  | some i =>
    simp only [flagged,marked,hU,map_smul,← Finset.smul_sum,hr]
    rw [add_comm]
    exact (flag_sectors z hz hs _ _ (ht i) (hh i)).2.2.1

theorem flag_block (z : ℝ) (hz : 0 ≤ z) (hs : z < 1/8)
    (P Q : Op ι →ₗ[ℝ] Op ι) (hp : MonotoneMap P)
    (pid : ∀ A, P (P A) = P A) (qid : ∀ A, Q (Q A) = Q A)
    (hc : ∀ A, P (Q A) = Q (P A))
    (D : Op ι) (T U : R → Op ι) (S : R → R → Op ι)
    (hd : D.PosSemidef) (ht : ∀ i, (T i).PosSemidef) (hu : ∀ i, (U i).PosSemidef)
    (hS : ∀ i j, (S i j).PosSemidef)
    (hpt : ∀ i, P (T i) = T i) (hqu : ∀ j, Q (U j) = U j)
    (htd : ∑ i, Q (T i) = D) (hud : ∑ j, P (U j) = D)
    (hx : ∀ i, Close z (∑ j, P (S i j)) (T i))
    (hy : ∀ j, Close z (∑ i, Q (S i j)) (U j)) :
    ∃ F : Option R → Option R → Op ι,
      (∀ i j, (F i j).PosSemidef) ∧
      (∀ i, ∑ j, P (F i j) = marked z D T i) ∧
      (∀ j, ∑ i, Q (F i j) = marked z D U j) ∧
      ∑ i, ∑ j, Q (P (F i j)) = D := by
  let H i := ∑ j, P (S i j)
  let K j := ∑ i, Q (S i j)
  let V := ∑ j, P (K j)
  have hv : Close z V D := by
    rw [← hud]
    exact close_sum fun j => close_map hp (hy j)
  have hv' : ∑ i, Q (H i) = V := by
    simp only [V,H,K,map_sum,hc]
    rw [Finset.sum_comm]
  let X i := slack z (T i) (H i)
  let Y j := slack z (U j) (K j)
  let F := flagged z D V S X Y
  have hx' : ∀ i, ∑ j, P (F i j) = marked z D T i := by
    apply flag_row z hz hs D V T H Y P S _ _ ht hx (fun _ => rfl)
    · simp only [slack,H,map_sub,map_smul,hpt,map_sum,pid]
      exact fun _ => trivial
    · simp only [Y,slack,map_sub,map_smul,Finset.sum_sub_distrib,← Finset.smul_sum,hud,V]
    · rw [← hud,map_sum]; simp_rw [pid]
    · simp only [V,map_sum,pid]
  refine ⟨F, ?_, hx', ?_, ?_⟩
  · intro i j
    cases i <;> cases j
    · exact (flag_sectors z hz hs _ _ hd hv).2.1
    · exact (flag_sectors z hz hs _ _ (hu _) (hy _)).1
    · exact (flag_sectors z hz hs _ _ (ht _) (hx _)).1
    · exact (hS _ _).smul (flag_nonneg hz hs)
  · have he (i j) : F i j = flagged z D V (fun j i => S i j) Y X j i := by
      cases i <;> cases j <;> rfl
    simp_rw [he]
    apply flag_row z hz hs D V U K X Q (fun j i => S i j) _ _ hu hy (fun _ => rfl)
    · simp only [slack,K,map_sub,map_smul,hqu,map_sum,qid]
      exact fun _ => trivial
    · simp only [X,slack,map_sub,map_smul,Finset.sum_sub_distrib,← Finset.smul_sum,htd,hv']
    · rw [← htd,map_sum]; simp_rw [qid]
    · rw [← hv',map_sum]; simp_rw [qid]
  · have hqd : Q D = D := by rw [← htd,map_sum]; simp_rw [qid]
    simp only [← map_sum,hx']
    rw [Fintype.sum_option]
    simp only [marked,← Finset.smul_sum,map_add,map_smul,map_sum,hqd,htd]
    module

end TwoD.J
