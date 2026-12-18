import Foundation
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator Classical ComplexOrder MatrixOrder
namespace TwoD.D
set_option maxHeartbeats 400000

variable {k : ℕ}
abbrev Outputs (k : ℕ) := (Fin k → Bit) × Bit

def opposite (x : Bit) : Bit := 1-x

theorem opposite_twice (x : Bit) : opposite (opposite x) = x := by
  fin_cases x <;> rfl

def toggle (j : Fin k) (x : Outputs k) : Outputs k :=
  (Function.update x.1 j (opposite (x.1 j)),opposite x.2)

theorem toggle_twice (j : Fin k) : Function.Involutive (toggle j) := by
  intro x
  simp [toggle,opposite_twice]

def hit (j : Fin k) (x : Outputs k) : ℝ := if x.1 j = x.2 then 1 else 0

def hits (x : Outputs k) : ℝ := ∑ j, hit j x

theorem hit_toggle (j : Fin k) (x : Outputs k) : hit j (toggle j x) = hit j x := by
  have h : Function.Injective opposite := Function.Involutive.injective opposite_twice
  simp [hit,toggle,h.eq_iff]

theorem hits_positive {j : Fin k} {x : Outputs k} (h : x.1 j = x.2) : 0 < hits x := by
  apply Finset.sum_pos' (fun i _ => ?_) ⟨j,Finset.mem_univ _,by simp [hit,h]⟩
  unfold hit
  split <;> norm_num

theorem hits_pair {j : Fin k} {x : Outputs k} (h : x.1 j = x.2) :
    hits x + hits (toggle j x) = k + 1 := by
  rw [hits,hits,← Finset.sum_add_distrib]
  have he (i : Fin k) : hit i x + hit i (toggle j x) = 1 + if i = j then 1 else 0 := by
    by_cases hi : i = j
    · subst i
      rw [hit_toggle]
      simp [hit,h]
    · simp only [hit,toggle,Function.update_of_ne hi,ite_eq_right hi,add_zero]
      generalize x.1 i = a
      generalize x.2 = b
      fin_cases a <;> fin_cases b <;> norm_num [opposite]
  simp [he,Finset.sum_add_distrib]

def penalty (x : Outputs k) : ℝ := (k + 1 - hits x) / hits x

theorem pair_scalar (z w : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 * (star z * w).re ≤ b/a * ‖z‖^2 + a/b * ‖w‖^2 := by
  simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.sq_norm,Complex.normSq_apply]
  field_simp
  nlinarith only [sq_nonneg (b*z.re-a*w.re),sq_nonneg (b*z.im-a*w.im)]

theorem pair_entry {ρ : Op (Outputs k)} (hp : ρ.PosSemidef) (j : Fin k) (x : Outputs k) :
    2 * (hit j x * (ρ x (toggle j x)).re) ≤ hit j x * penalty x * (ρ x x).re +
      hit j (toggle j x) * penalty (toggle j x) * (ρ (toggle j x) (toggle j x)).re := by
  rw [hit_toggle]
  by_cases h : x.1 j = x.2
  · have ha := hits_positive h
    have hb := hits_positive (x := toggle j x) (j := j) (by simp [toggle,h])
    have he := hits_pair h
    rw [show hit j x = 1 by simp [hit,h],one_mul,one_mul,one_mul,penalty,penalty,
      show (k:ℝ)+1-hits x = hits (toggle j x) by linarith,
      show (k:ℝ)+1-hits (toggle j x) = hits x by linarith]
    obtain ⟨Z,hZ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
    rw [hZ,star_eq_conjTranspose]
    simp only [Matrix.mul_apply,conjTranspose_apply,Complex.re_sum,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    simpa [Complex.star_def,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re] using
      pair_scalar (Z i x) (Z i (toggle j x)) ha hb
  · simp [hit,h]

/-- Expand the lifted Bell effect in the computational basis. Its nonzero rows
have exactly two entries, the diagonal and the joint bit flip. -/
def bellEffect (j : Fin k) : Op (Outputs k) :=
  Matrix.of fun x y => (hit j x : ℂ) * ((if y = x then 1 else 0) + (if y = toggle j x then 1 else 0)) / 2

theorem effect_entry (j : Fin k) (x y : Outputs k) :
    bellEffect j x y = if ∀ i, i ≠ j → x.1 i = y.1 i then
      bell (x.1 j,x.2) (y.1 j,y.2) else 0 := by
  have he : x.1 j = x.2 → (∀ i, i ≠ j → x.1 i = y.1 i) → y.1 j = y.2 →
      y = x ∨ y = toggle j x := by
    intro hx h hy
    have hb : y.2 = x.2 ∨ y.2 = opposite x.2 := by
      generalize y.2 = a
      generalize x.2 = b
      fin_cases a <;> fin_cases b <;> decide
    rcases hb with he|he
    · left
      refine Prod.ext (funext fun i => ?_) he
      by_cases hi : i = j
      · subst i; exact hy.trans (he.trans hx.symm)
      · exact (h _ hi).symm
    · right
      refine Prod.ext (funext fun i => ?_) he
      by_cases hi : i = j
      · subst i; simp [toggle,hx,hy,he]
      · simp [toggle,hi,h _ hi]
  have hn : x ≠ toggle j x := by
    intro h
    have ht : x.2 = opposite x.2 := congrArg Prod.snd h
    revert ht
    generalize x.2 = a
    fin_cases a <;> decide
  by_cases hy : y = x
  · subst y; by_cases hx : x.1 j = x.2 <;> simp [bellEffect,hit,hx,hn,bell,div_eq_mul_inv]
  by_cases hf : y = toggle j x
  · subst y
    have hi : Function.Injective opposite := Function.Involutive.injective opposite_twice
    have hrest : ∀ i, i ≠ j → x.1 i = (toggle j x).1 i := fun i h => by simp [toggle,h]
    rw [ite_eq_left hrest,bellEffect,of_apply,ite_eq_right hn.symm,ite_eq_left rfl]
    by_cases hx : x.1 j = x.2 <;>
      simp [hit,hx,bell,div_eq_mul_inv,toggle,hi.eq_iff]
  simp only [bellEffect,of_apply,ite_eq_right hy,ite_eq_right hf,add_zero,mul_zero,zero_div]
  split
  · next h =>
    simp [bell,show ¬(x.1 j = x.2 ∧ y.1 j = y.2) from fun hh =>
      (he hh.1 h hh.2).elim hy hf]
  · rfl

theorem effect_trace (j : Fin k) (ρ : Op (Outputs k)) :
    (trace (bellEffect j * ρ)).re =
      (∑ x, (hit j x * (ρ x x).re + hit j x * (ρ (toggle j x) x).re)) / 2 := by
  simp only [trace,diag_apply,Matrix.mul_apply,bellEffect,of_apply,mul_add,add_div,
    mul_ite,mul_one,mul_zero,ite_div,zero_div,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,Complex.re_sum,Complex.add_re]
  simp [div_eq_mul_inv,Complex.mul_re,Complex.mul_im,Finset.sum_mul]
  ring

theorem many_bell {ρ : Op (Outputs k)} (hp : ρ.PosSemidef) (ht : trace ρ = 1) :
    ∑ j, (trace (bellEffect j * ρ)).re ≤ (k+1 : ℝ)/2 := by
  have hcross (j : Fin k) : (∑ x, hit j x * (ρ (toggle j x) x).re) ≤
      ∑ x, hit j x * penalty x * (ρ x x).re := by
    let f (x : Outputs k) := hit j x * penalty x * (ρ x x).re
    have h1 := Finset.sum_le_sum (s := Finset.univ) (fun x _ => pair_entry hp j x)
    have hr : (∑ x, f (toggle j x)) = ∑ x, f x :=
      Equiv.sum_comp (toggle_twice j).toPerm f
    have hev (x : Outputs k) : (ρ (toggle j x) x).re = (ρ x (toggle j x)).re := by
      rw [← hp.isHermitian.apply]
      rfl
    simp_rw [hev]
    rw [← Finset.mul_sum,Finset.sum_add_distrib] at h1
    unfold f at hr
    rw [hr] at h1
    linarith
  simp_rw [effect_trace,Finset.sum_add_distrib]
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (Finset.sum_le_sum fun j _ => add_le_add le_rfl (hcross j)).trans ?_
  simp only [← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  have he : ∑ x, (ρ x x).re = 1 := by simpa [trace] using congrArg Complex.re ht
  calc
    _ ≤ ∑ x, (k+1:ℝ) * (ρ x x).re := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,← Finset.sum_mul,← add_mul]
      apply mul_le_mul_of_nonneg_right _ (Complex.nonneg_iff.mp ((show 0 ≤ ρ x x from hp.diag_nonneg))).1
      change hits x + hits x * penalty x ≤ _
      by_cases hz : hits x = 0
      · simp [hz]; positivity
      · rw [penalty,mul_div_cancel₀ _ hz]; linarith
    _ = _ := by rw [← Finset.mul_sum,he,mul_one]

end TwoD.D
