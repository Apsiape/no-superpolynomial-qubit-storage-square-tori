import LaneJ.History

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

variable {M C : ℝ} {F : Alg d} {T : ℕ → Trial d}


variable {x : S}

theorem off_axis_contact (hx : x ∈ probes a r k)
    (hg : p + advance k q ≤ r)
    (hc : ¬Disjoint (allowed a p q) (around a x j)) :
    a.d x ≤ j+q ∧ r ≤ p+j+q+2*k+(a.d x)/50+2 ∧
    998*(q+k) ≤ 2*j+4 ∧ around a x j ⊆ fourBalls a r (16*(j+1)) := by
  obtain ⟨y,ha,hb⟩ := Finset.not_disjoint_iff.mp hc
  have ht := (Finset.mem_filter.mp hx).2
  obtain ⟨_,hu,hv⟩ := Finset.mem_filter.mp ha
  obtain ⟨_,hi,hl⟩ := Finset.mem_filter.mp hb
  unfold advance at hg
  unfold offset at ht hi hl
  refine ⟨by omega,by omega,by omega,?_⟩
  intro z hz
  obtain ⟨hm,hz₁,hz₂⟩ := Finset.mem_filter.mp hz
  unfold offset at hz₁ hz₂
  exact Finset.mem_filter.mpr ⟨hm,by omega,by omega,by omega⟩

theorem off_axis_history (h : Trail d a k p P r) (hx : x ∈ probes a r k)
    (hs : Supported d (around a x j) X) : ‖P⁻¹*X*P‖ ≤ exp (64*((j:ℝ)+1))*‖X‖ := by
  induction h with
  | nil =>
    rw [unit_inv_one,one_mul,mul_one]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_exp_iff.mpr (by positivity))
  | @cons s i t A B hj ha hi hy hz tail ih =>
    by_cases hd : Disjoint (allowed a s i) (around a x j)
    · have he := (supported_prod _ _ _ _ ha hs).2 hd
      rw [inv_prod hi (trail_unit tail),mul_assoc B⁻¹,← mul_assoc _ A B,
        mul_assoc B⁻¹,mul_assoc A⁻¹,← he.eq,← mul_assoc A⁻¹,inv_left hi,one_mul]
      exact ih hx
    · have ht := (off_axis_contact hx (trail_order tail) hd).2.2.2
      have hh := (first_contact (Trail.cons hj ha hi hy hz tail) (supported_mono ht hs)).2
      push_cast at hh
      convert hh using 3
      ring

theorem off_axis_sum (h : Trail d a k p P r) (hx : x ∈ probes a r k)
    (hs : Expanded d (around a x) 64 X M) : ‖P⁻¹*X*P‖ ≤ exp 64*M := by
  induction hs with
  | single j ht =>
    rw [← mul_assoc,← exp_add,show 64+64*(j:ℝ) = 64*((j:ℝ)+1) by ring]
    exact off_axis_history h hx ht
  | add _ _ ih ij =>
    rw [mul_add,add_mul,mul_add]
    exact (norm_add_le ..).trans (add_le_add ih ij)
  | relax _ he ih => exact ih.trans (mul_le_mul_of_nonneg_left he (exp_pos _).le)

theorem contact_C2 {L : ℕ} {e : Sites (Torus L)} {a : Axes (Torus L)}
    {P V : Alg e} (h : Trail e a k p P r) (hv : IsUnit V)
    (hs : CollarSupport a r k V C) : conjugates a r k (V*P) (C+64) := by
  intro x hx j X hX
  rw [inv_prod hv (trail_unit h),mul_assoc P⁻¹,← mul_assoc _ V P,mul_assoc P⁻¹]
  apply (off_axis_sum h hx (hs x hx j X hX)).trans
  rw [← mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [Real.exp_le_exp]; linarith [Nat.cast_nonneg (α := ℝ) j]

end TwoD.J
