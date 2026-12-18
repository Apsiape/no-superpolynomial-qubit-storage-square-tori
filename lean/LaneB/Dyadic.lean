import LaneB.StripShift
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


def scaleCauchy (i : ℕ) (t : ℝ) := (2:ℝ)^i * (1 + (2^i*t)^2)⁻¹

def coverCost (n : ℕ) (t : ℝ) := ∑ i ∈ Finset.range (n+1), scaleCauchy i t

theorem scale_int (i : ℕ) : Integrable (scaleCauchy i) :=
  (integrable_inv_one_add_mul_sq (b := 2^i) (by positivity)).const_mul _

theorem cover_int (n : ℕ) : Integrable (coverCost n) :=
  integrable_finsetSum _ fun i _ => scale_int i

theorem cover_mass (n : ℕ) : (∫ t, coverCost n t) = (n+1:ℝ) * Real.pi := by
  have he (i : ℕ) : (∫ t, scaleCauchy i t) = Real.pi := by
    unfold scaleCauchy
    rw [integral_const_mul,integral_univ_inv_one_add_mul_sq,abs_of_pos (by positivity)]
    field_simp
  unfold coverCost
  rw [integral_finsetSum _ (fun i _ => scale_int i)]
  simp [he]

theorem cover_part {i n : ℕ} (hi : i ≤ n) (t : ℝ) : scaleCauchy i t ≤ coverCost n t :=
  Finset.single_le_sum (f := fun j => scaleCauchy j t)
    (fun j _ => by unfold scaleCauchy; positivity) (Finset.mem_range.mpr (by omega))

theorem cover_base (n : ℕ) (t : ℝ) : (1+t^2)⁻¹ ≤ coverCost n t := by
  simpa [scaleCauchy] using cover_part (Nat.zero_le n) t

theorem cover_le {t : ℝ} (ht : |t| ≤ 1) (n : ℕ) :
    ∃ i ≤ n, 2^i * |t| ≤ 1 ∧ (i = n ∨ 1 ≤ 2*2^i*|t|) := by
  induction n with
  | zero => exact ⟨0,le_rfl,by simpa,Or.inl rfl⟩
  | succ n ih =>
    rcases ih with ⟨i,hi,h1,h2|h2⟩
    · subst i
      rcases le_total (2^(n+1)*|t|) 1 with h|h
      · exact ⟨_,le_rfl,h,Or.inl rfl⟩
      · exact ⟨n,Nat.le_succ _,h1,Or.inr (by rwa [pow_succ,mul_comm ((2:ℝ)^n)] at h)⟩
    · exact ⟨i,by omega,h1,Or.inr h2⟩

theorem cover_small {n : ℕ} {t : ℝ} (ht : |t| ≤ 1) {a B : ℝ} (hb : 0 ≤ B)
    (h1 : a ≤ 2^n * B) (h2 : |t| * a ≤ B) : a ≤ 4*B*coverCost n t := by
  obtain ⟨i,hi,h,h'⟩ := cover_le ht n
  have hc : (2:ℝ)^i ≤ 2*scaleCauchy i t := by
    rw [scaleCauchy,← mul_assoc,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm 2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hj : |2^i*t| ≤ 1 := by rwa [abs_mul,abs_of_pos (by positivity)]
    nlinarith [sq_abs (2^i*t),abs_nonneg (2^i*t)]
  have ha : a ≤ 2*2^i*B := by
    rcases h' with rfl|hh
    · exact h1.trans (by nlinarith [show 0 ≤ (2:ℝ)^i*B by positivity])
    · have hp : 0 < |t| := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hh) (by positivity)
      apply (mul_le_mul_iff_right₀ hp).mp
      exact h2.trans (by nlinarith [mul_le_mul_of_nonneg_right hh hb])
  apply ha.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (cover_part hi t) (by positivity : 0 ≤ 4*B))
  nlinarith [mul_le_mul_of_nonneg_right hc hb]


end TwoD.B
