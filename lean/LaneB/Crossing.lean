import LaneB.Layers
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

def beyond (p : S → ℕ) (s : ℕ) := fun x => p x - s

def window (p : S → ℕ) (k w : ℕ) :=
  Finset.univ.filter fun x => k ≤ p x + w ∧ p x ≤ k + w

def inside (m k : ℕ) : ℝ := if k ≤ m then 1 else 0

def boundary (m k : ℕ) := Real.exp (-|(k:ℝ)-m|)

def charge (m k w : ℕ) (Q : ℝ) := inside m k + boundary m k * Real.exp ((2*Q+1)*w)

theorem inside_nn (m k : ℕ) : 0 ≤ inside m k := by unfold inside; split <;> simp

theorem charge_nn (m k w : ℕ) (Q : ℝ) : 0 ≤ charge m k w Q :=
  add_nonneg (inside_nn _ _) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

theorem crossed {m k w : ℕ} {q Q : ℝ} (hq : q ≤ Q) (h : k ≤ m+w) (g : m < k+w) :
    Real.exp (q*(2*w:ℝ)) ≤ charge m k w Q := by
  apply le_add_of_nonneg_of_le (inside_nn _ _)
  rw [boundary,← Real.exp_add,Real.exp_le_exp]
  have h' : (k:ℝ) ≤ m+(w:ℝ) := by exact_mod_cast h
  have g' : (m:ℝ) < k+(w:ℝ) := by exact_mod_cast g
  have hh : |(k:ℝ)-m| ≤ w := abs_le.mpr ⟨by linarith,by linarith⟩
  nlinarith [mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) w)]

theorem inside_le {m k w : ℕ} (Q : ℝ) (h : k+w ≤ m) : 1 ≤ charge m k w Q := by
  rw [charge,inside,ite_eq_left (by omega : k ≤ m)]
  exact le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

theorem bracket_layer {p : S → ℕ} {m n : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {X A : Alg d} (hx : Supported d (zone p m) X)
    (ha : Supported d (zone p (m+n)) A) (N : ℕ) :
    layerWeight p N q (bracket A X) ≤ 8 * (Real.exp (q*n) * ‖A‖) *
      (Real.exp (q*m) * ‖X‖) := by
  have h := supported_bracket ha (supported_mono (zone_mono p (Nat.le_add_right m n)) hx)
  apply (layer_bound hq h N).trans
  apply (mul_le_mul_of_nonneg_left (bracket_norm A X) (by positivity : 0 ≤ 4 * Real.exp _)).trans_eq
  rw [Nat.cast_add,mul_add,Real.exp_add]
  ring

theorem window_layer {p : S → ℕ} {m s k w : ℕ} {q Q : ℝ} (hq : 1 ≤ q) (hQ : q ≤ Q)
    {X A : Alg d} (hx : Supported d (zone (beyond p s) m) X)
    (ha : Supported d (window p k w) A) (N : ℕ) :
    layerWeight (beyond p s) N q (bracket A X) ≤ 8 * (charge (s+m) k w Q * ‖A‖) *
      (Real.exp (q*m) * ‖X‖) := by
  by_cases hi : k ≤ s+m+w
  · by_cases ho : k+w ≤ s+m
    · have hsub : window p k w ⊆ zone (beyond p s) (m+0) := by
        intro x h
        have h' := (Finset.mem_filter.mp h).2.2
        rw [mem_zone,beyond]; omega
      apply (bracket_layer hq hx (supported_mono hsub ha) N).trans
      rw [Nat.cast_zero,mul_zero,Real.exp_zero]
      gcongr
      exact inside_le Q ho
    · have hsub : window p k w ⊆ zone (beyond p s) (m+2*w) := by
        intro x h
        have h' := (Finset.mem_filter.mp h).2.2
        rw [mem_zone,beyond]; omega
      apply (bracket_layer hq hx (supported_mono hsub ha) N).trans
      rw [Nat.cast_mul,Nat.cast_ofNat]
      gcongr
      exact crossed hQ hi (lt_of_not_ge ho)
  · have hd : Disjoint (window p k w) (zone (beyond p s) m) := by
      apply Finset.disjoint_left.mpr
      intro x h g
      have h' := (Finset.mem_filter.mp h).2.1
      rw [mem_zone,beyond] at g
      omega
    have he := (supported_prod _ _ _ _ ha hx).2 hd
    rw [bracket,he.eq,sub_self]
    have hn := charge_nn (s+m) k w Q
    simp only [layerWeight,map_zero,norm_zero,mul_zero,Finset.sum_const_zero]
    positivity

end TwoD.B
