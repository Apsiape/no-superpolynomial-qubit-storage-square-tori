import LaneB.PerTail
import LaneB.PatchGain
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {τ : Type} [DecidableEq τ]
theorem local_prod_unit {D : τ → Op ι} {l : List τ}
    (hd : ∀ i ∈ l, IsUnit (D i)) : IsUnit (l.map D).prod := by
  induction l with
  | nil => exact isUnit_one
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons]
    exact (hd i (by simp)).mul (ih (fun j hj => hd j (by simp [hj])))

theorem similarity_price {D X : Op ι} {B : ℝ} (h : ‖D⁻¹‖ * ‖D‖ ≤ B) :
    ‖similarity D X‖ ≤ B * ‖X‖ := by
  rw [similarity_apply]
  calc
    _ ≤ ‖D⁻¹‖ * ‖X‖ * ‖D‖ := (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ _ := by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

structure ProtectedRoots (d : Sites S) (D : Alg d) (T B q M ε : ℝ) (H V : Alg d)
    (s : Finset S) : Prop where
  error : ∀ t : ℝ, |t| ≤ T → ‖evolve H V t - averageOut sᶜ (evolve H V t)‖ ≤ ε
  marks : ∃ (n : ℕ) (E : Fin n → Finset S) (F : Fin n → Alg d) (R : Alg d),
    D = (Finset.univ.toList.map F).prod * R ∧ IsUnit R ∧ ‖R⁻¹‖*‖R‖ ≤ B ∧
    (∀ i, IsUnit (F i)) ∧ (∀ i, Supported d (E i) (F i)) ∧ (∀ i, ‖(F i)⁻¹‖*‖F i‖ ≤ B) ∧
    (∀ i j, i ≠ j → Disjoint (E i) (E j)) ∧ (∀ i, Disjoint s (E i)) ∧
    (∀ t : ℝ, |t| ≤ T → ∀ I, ‖marked d E I (evolve H V t)‖ ≤ q^I.card * M) ∧
    B * Real.sqrt (2*q) * n ≤ 1

theorem root_small {D H V : Alg d} {s : Finset S} {T B q M ε : ℝ}
    (hb : 0 ≤ B) (hq : 0 ≤ q) (hm : ε ≤ M)
    (h : ProtectedRoots d D T B q M ε H V s) {t : ℝ} (ht : |t| ≤ T) :
    ‖similarity D (evolve H V t - averageOut sᶜ (evolve H V t))‖ ≤
      B * (Real.sqrt (ε*M)*Real.exp 1) := by
  obtain ⟨n,E,F,R,hd,hr,hc,hf,hs,hf',he,hn,hx,hy⟩ := h.marks
  rw [hd,similarity_pair (local_prod_unit (fun i _ => hf i)) hr]
  apply (similarity_price hc).trans
  apply mul_le_mul_of_nonneg_left _ hb
  refine simultaneous_patches (E := E) hb hq _ (Finset.nodup_toList _) (fun i _ => hf i)
    (fun i _ => hs i) (fun i _ j _ => he i j) (fun i _ => hf' i)
    (h.error t ht) hm ?_ (fun I _ => hx t ht I) ?_
  · intro i _
    have h1 : Supported d s (averageOut sᶜ (evolve H V t)) := by simpa using avg_support sᶜ (evolve H V t)
    exact supported_mono (fun _ hh => Finset.mem_compl.mpr (Finset.disjoint_left.mp (hn i) hh)) h1
  · simpa using hy

theorem root_large {D H V : Alg d} {s : Finset S} {B : ℝ} (hh : H.IsHermitian)
    (hb : ‖D⁻¹‖*‖D‖ ≤ B) (t : ℝ) :
    ‖similarity D (evolve H V t - averageOut sᶜ (evolve H V t))‖ ≤ B * (2*‖V‖) := by
  apply (similarity_price hb).trans
  apply mul_le_mul_of_nonneg_left _ ((by positivity : 0 ≤ ‖D⁻¹‖*‖D‖).trans hb)
  have h := avg_norm sᶜ (evolve H V t)
  exact (norm_sub_le _ _).trans (by rw [← evolve_norm hh V t]; linarith)

set_option maxHeartbeats 800000 in
theorem root_perimeter {D H V : Alg d} {s : Finset S} {T B q M ε Z y : ℝ}
    (hh : H.IsHermitian) (hy : |y| ≤ 1/2)
    (hb : 0 ≤ B) (hq : 0 ≤ q) (hm : ε ≤ M) (hz : ‖D⁻¹‖*‖D‖ ≤ Z)
    (h : ProtectedRoots d D T B q M ε H V s) :
    ‖similarity D (cutIntegral y H V - averageOut sᶜ (cutIntegral y H V))‖ ≤
      B * (Real.sqrt (ε*M)*Real.exp 1) * nearMass y +
      Z * (2*‖V‖) * perTailRate T * tailMass := by
  have hZ : 0 ≤ Z := (by positivity : 0 ≤ ‖D⁻¹‖*‖D‖).trans hz
  let P := ((ContinuousLinearMap.mul ℂ (Alg d)).flip D).comp ((ContinuousLinearMap.mul ℂ (Alg d) D⁻¹).comp (ContinuousLinearMap.id ℂ (Alg d) - projectOnto d s))
  have pe (X : Alg d) : P X = similarity D (X - averageOut sᶜ X) := rfl
  have hn (t : ℝ) (ht : |t| ≤ T) : ‖P (evolve H V t)‖ ≤ B * (Real.sqrt (ε*M)*Real.exp 1) := by
    rw [pe]
    exact root_small hb hq hm h ht
  have hf (t : ℝ) : ‖P (evolve H V t)‖ ≤ Z * (2*‖V‖) := by
    rw [pe]
    exact root_large hh hz t
  rw [← pe]
  exact split_cut_integral (V := V) (T := T) (A := B * (Real.sqrt (ε*M)*Real.exp 1))
    (B := Z * (2*‖V‖)) hh hy P (by positivity) (by positivity) hn hf

end TwoD.B
