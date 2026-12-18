import LaneJ.Error

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

open Real
set_option maxHeartbeats 1200000
variable {h r n : ℕ} {u v H : ℝ} {B : Op ι} {I : Type}


theorem pos_m {A : Op ι} {a : ℝ} (h : 0 ≤ a) (hp : 0 ≤ A) : 0 ≤ a • A :=
  ((Matrix.nonneg_iff_posSemidef.mp hp).smul h).nonneg

theorem scale_m {T : Op ι} {a b : ℝ} (h : a ≤ b) (hp : 0 ≤ T) : a • T ≤ b • T := by
  rw [← sub_nonneg, ← sub_smul]
  exact pos_m (sub_nonneg.mpr h) hp

theorem mono_m {X Y : Op ι} {a : ℝ} (h : 0 ≤ a) (hp : X ≤ Y) : a • X ≤ a • Y := by
  rw [← sub_nonneg, ← smul_sub]
  exact pos_m h (sub_nonneg.mpr hp)

def gate (u : ℝ) (h r : ℕ) := exp (u*((r:ℝ) - 60*h))
def raw (v : ℝ) (h r : ℕ) := exp (v*((r:ℝ) - 66*h))
def discard (v H : ℝ) (n h r : ℕ) :=
  if r ≤ 60*h then n*H*raw v h (60*h) else raw v h r

theorem gate_ge (hu : 0 ≤ u) (hr : 60*h ≤ r) : 1 ≤ gate u h r := by
  have hs : 60*(h:ℝ) ≤ r := by exact_mod_cast hr
  exact one_le_exp_iff.mpr (mul_nonneg hu (sub_nonneg.mpr hs))

theorem raw_ge (hv : 0 ≤ v) (hr : 66*h ≤ r) : 1 ≤ raw v h r := by
  have hs : 66*(h:ℝ) ≤ r := by exact_mod_cast hr
  exact one_le_exp_iff.mpr (mul_nonneg hv (sub_nonneg.mpr hs))

theorem raw_le (hv : 0 ≤ v) (hr : r ≤ 60*h) : raw v h r ≤ raw v h (60*h) := by
  unfold raw
  rw [Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (Nat.cast_le.mpr hr) le_rfl) hv

theorem raw_pos (v : ℝ) (h r : ℕ) : 0 < raw v h r := exp_pos _

theorem disc_upper (hn : 0 ≤ H) (n h r : ℕ) (v : ℝ) :
    discard v H n h r ≤ n*H*raw v h (60*h) + raw v h r := by
  have hh := raw_pos v h (60*h)
  have hr := raw_pos v h r
  unfold discard
  split
  · exact le_add_of_nonneg_right hr.le
  · exact le_add_of_nonneg_left (by positivity)

variable {s : Finset I} {f : I → Op ι} {j : I → ℕ}

theorem exp_sum_bound (A : ℝ) (hs : ∑ i ∈ s, exp (v*(j i:ℝ)) • f i ≤ H • B)
    (r : ℕ) :
    ∑ i ∈ s, exp (v*((↑(r+j i):ℝ)-A)) • f i ≤ (exp (v*((r:ℝ)-A))*H) • B := by
  have he (i : I) : exp (v*((↑(r+j i):ℝ)-A)) =
      exp (v*((r:ℝ)-A)) * exp (v*(j i:ℝ)) := by
    rw [← exp_add,Nat.cast_add]; congr 1; ring
  simp only [he,mul_smul,← Finset.smul_sum]
  exact mono_m (exp_pos _).le hs

theorem gate_bound (hs : ∑ i ∈ s, exp (u*(j i:ℝ)) • f i ≤ B) (r h : ℕ) :
    ∑ i ∈ s, gate u h (r+j i) • f i ≤ gate u h r • B := by
  simpa only [gate, mul_one] using exp_sum_bound (H := 1) (B := B) (v := u)
    (f := f) (s := s) (j := j) (60*h) (by rw [one_smul]; exact hs) r

theorem late_bound (hs : ∑ i ∈ s, exp (v*(j i:ℝ)) • f i ≤ B)
    (hr : 60*h < r) (n : ℕ) (H : ℝ) :
    ∑ i ∈ s, discard v H n h (r+j i) • f i ≤ discard v H (n+1) h r • B := by
  have hd (i : I) : discard v H n h (r+j i) = raw v h (r+j i) := by
    rw [discard,ite_eq_right (show ¬r+j i ≤ 60*h by omega)]
  simp_rw [hd]
  rw [discard,ite_eq_right (not_le.mpr hr)]
  simpa only [raw, mul_one] using exp_sum_bound (H := 1) (B := B) (v := v)
    (f := f) (s := s) (j := j) (66*h) (by rw [one_smul]; exact hs) r

theorem early_bound (hp : 0 ≤ B) (hn : 0 ≤ H) (hv : 0 ≤ v)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hc : ∑ i ∈ s, f i ≤ B)
    (hs : ∑ i ∈ s, exp (v*(j i:ℝ)) • f i ≤ H • B)
    (hr : r ≤ 60*h) (n : ℕ) :
    ∑ i ∈ s, discard v H n h (r+j i) • f i ≤ discard v H (n+1) h r • B := by
  have hh := raw_pos v h (60*h)
  have hm := mono_m (show 0 ≤ n*H*raw v h (60*h) by positivity) hc
  have he := exp_sum_bound (66*h) hs r
  have hd : (raw v h r * H) • B ≤ (raw v h (60*h) * H) • B :=
    scale_m (mul_le_mul_of_nonneg_right (raw_le hv hr) hn) hp
  have ha := add_le_add hm (he.trans hd)
  rw [Finset.smul_sum,← Finset.sum_add_distrib,← add_smul] at ha
  rw [discard,ite_eq_left hr,Nat.cast_succ,
      show ((n:ℝ)+1)*H*raw v h (60*h) = n*H*raw v h (60*h)+raw v h (60*h)*H by ring]
  refine le_trans (Finset.sum_le_sum ?_) ha
  intro i hi
  rw [← add_smul]
  exact scale_m (disc_upper hn n h (r+j i) v) (hf i hi)

end TwoD.J
