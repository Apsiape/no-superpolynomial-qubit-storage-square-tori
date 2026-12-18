import LaneJ.Inputs
import LaneJ.Root

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {s t u v : Finset S} {A B X Y : Alg d}

open Real
set_option maxHeartbeats 1400000
variable {k r j p q h : ℕ} {a : Axes S} {P Q : Alg d}


theorem trail_order (h : Trail d a k p P r) : p ≤ r := by
  induction h with
  | nil => exact le_rfl
  | cons _ _ _ _ _ _ ih => omega

theorem trail_unit (h : Trail d a k p P r) : IsUnit P := by
  induction h with
  | nil => exact isUnit_one
  | cons _ _ hi _ _ _ ih => exact hi.mul ih

theorem trail_append (h : Trail d a k p P r) (hj : k ≤ j)
    (hs : Supported d (allowed a r j) X) (hi : IsUnit X) (hx : ‖X‖ ≤ 2) (hy : ‖X⁻¹‖ ≤ 2) :
    Trail d a k p (P*X) (r+advance k j) := by
  induction h with
  | nil s =>
    rw [one_mul]
    simpa only [mul_one] using Trail.cons hj hs hi hx hy (Trail.nil _)
  | cons hj' hs' hi' hx' hy' _ ih =>
    rw [mul_assoc]
    exact Trail.cons hj' hs' hi' hx' hy' (ih hs)

theorem trail_gap (h : Trail d a k p P r) :
    Supported d (a.active.filter fun x => 100*a.R x + 6*(100*k+a.d x) < 100*r) P := by
  induction h with
  | nil => exact sup_one _ _
  | @cons s j t X Y hj hs hi hx hy tail ih =>
    apply sup_mul _ ih
    refine supported_mono ?_ hs
    intro x hx
    obtain ⟨hm,hr,hd⟩ := Finset.mem_filter.mp hx
    have ht := trail_order tail
    unfold advance at ht
    exact Finset.mem_filter.mpr ⟨hm,by omega⟩

theorem trail_local (h : Trail d a k p P r) (hj : r ≤ p+j) :
    Supported d (allowed a r j) P := by
  induction h with
  | nil => exact sup_one _ _
  | @cons s i t X Y hi hs _ _ _ tail ih =>
    apply sup_mul _ (ih (by omega))
    refine supported_mono ?_ hs
    intro x hx
    obtain ⟨hm,hr,hd⟩ := Finset.mem_filter.mp hx
    have ht := trail_order tail
    unfold advance at ht
    exact Finset.mem_filter.mpr ⟨hm,by omega,by omega⟩

theorem inv_prod (h : IsUnit A) (h' : IsUnit B) : (A*B)⁻¹ = B⁻¹*A⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [mul_assoc,← mul_assoc A⁻¹, inv_left h,one_mul,inv_left h']

theorem unit_inv_one (ι : Type) [Fintype ι] [DecidableEq ι] : (1:Op ι)⁻¹ = 1 :=
  Matrix.inv_eq_left_inv (one_mul _)

theorem norm_one_le' (ι : Type) [Fintype ι] [DecidableEq ι] : ‖(1:Op ι)‖ ≤ 1 := by
  simpa using product_norm (ι := ι) (m := 0) (fun _ => 1) (by intro i; exact Fin.elim0 i)

theorem trail_cost (h : Trail d a k p P r) :
    ‖P‖ ≤ exp ((r:ℝ)-p) ∧ ‖P⁻¹‖ ≤ exp ((r:ℝ)-p) := by
  induction h with
  | nil => simp only [unit_inv_one,sub_self,exp_zero,and_self]; exact norm_one_le' _
  | @cons s j t X Y hj hs hi hx hy tail ih =>
    have ht : (2:ℝ) ≤ exp ((advance k j:ℕ):ℝ) := by
      have he : 1 ≤ advance k j := by unfold advance; omega
      have hh : 1 ≤ (advance k j:ℝ) := by exact_mod_cast he
      linarith [Real.add_one_le_exp (advance k j)]
    have he : exp (advance k j) * exp ((t:ℝ)-↑(s+advance k j)) = exp ((t:ℝ)-s) := by
      rw [← exp_add,Nat.cast_add]; congr 1; ring
    constructor
    · exact (norm_mul_le ..).trans ((mul_le_mul (hx.trans ht) ih.1
        (norm_nonneg _) (exp_pos _).le).trans_eq he)
    · rw [inv_prod hi (trail_unit tail)]
      apply (norm_mul_le ..).trans
      rw [mul_comm]
      exact (mul_le_mul (hy.trans ht) ih.2 (norm_nonneg _) (exp_pos _).le).trans_eq he

theorem first_contact (h : Trail d a k p P r) (hs : Supported d (fourBalls a r j) X) :
    Supported d (allowed a r (2*j)) (P⁻¹*X*P) ∧
    ‖P⁻¹*X*P‖ ≤ exp (4*(j:ℝ))*‖X‖ := by
  have hX : Supported d (allowed a r (2*j)) X := by
    apply supported_mono _ hs
    intro x hx
    obtain ⟨ha,hb,hc,hd⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨ha,by omega,by omega⟩
  induction h with
  | nil =>
    rw [unit_inv_one,one_mul,mul_one]
    exact ⟨hX,le_mul_of_one_le_left (norm_nonneg _) (one_le_exp_iff.mpr (by positivity))⟩
  | @cons s i t A B hj ha hi hx hy tail ih =>
    by_cases halt : t ≤ s + 2*j
    · have h0 := Trail.cons hj ha hi hx hy tail
      have hb := trail_local h0 halt
      have hc := trail_cost h0
      have hh : (t:ℝ) ≤ s + 2*(j:ℝ) := by exact_mod_cast halt
      refine ⟨sup_mul (sup_mul (sup_inverse hb (trail_unit h0)) hX) hb,?_⟩
      calc
        _ ≤ (‖(A*B)⁻¹‖*‖X‖)*‖A*B‖ := (norm_mul_le ..).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le ..) (norm_nonneg _))
        _ ≤ (exp ((t:ℝ)-s)*‖X‖)*exp ((t:ℝ)-s) := by gcongr <;> [exact hc.2; exact hc.1]
        _ ≤ _ := by rw [mul_right_comm,← exp_add]; gcongr; linarith
    · have hd : Disjoint (allowed a s i) (fourBalls a t j) := by
        rw [Finset.disjoint_left]
        intro x ha hb
        have hu := (Finset.mem_filter.mp ha).2.1
        have hv := (Finset.mem_filter.mp hb).2.2.1
        have ht := trail_order tail
        unfold advance at ht
        omega
      have he := (supported_prod _ _ _ _ ha hs).2 hd
      rw [inv_prod hi (trail_unit tail),mul_assoc B⁻¹,← mul_assoc _ A B,
        mul_assoc B⁻¹,mul_assoc A⁻¹,← he.eq,← mul_assoc A⁻¹,inv_left hi,one_mul]
      exact ih hs hX

end TwoD.J
