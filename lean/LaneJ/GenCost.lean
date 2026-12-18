import LaneJ.Count
import LaneJ.History

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {S : Type} [Fintype S] [DecidableEq S] {a : Axes S} {d : Sites S}
variable {h r k i s j : ℕ} {e : Track} {w : Removal} {X Y : Alg d}
variable {A B C M N t : ℝ} {D : Drive d}
open Real
set_option maxHeartbeats 1700000

variable {q : ℝ}

def radiusFee (w : Removal) (k : ℕ) (q : ℝ) :=
  if steep w then -100*(k:ℝ) else q*200000*k

theorem rate_pay (h₀ : RangeOK h r k) (hd : dropped a h r k i s e w)
    (hq : q ≤ 14) (hp : 0 ≤ q) :
    q*(spanAt k s:ℝ) + -2000000000*s ≤ radiusFee w k q + -3*s := by
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by have := h₀.large; omega)
  have hk' : 100 ≤ (k:ℝ) := by exact_mod_cast h₀.large
  have hn := Nat.cast_nonneg (α := ℝ) s
  rw [radiusFee,spanAt]
  push_cast
  split
  · rename_i hr
    have ha : (k:ℝ) ≤ 1000*s := by exact_mod_cast (root_gaps h₀ hd).2.2.2 hr
    nlinarith [mul_le_mul_of_nonneg_right hq (show 0 ≤ (k:ℝ)+s+1 by positivity)]
  · nlinarith [mul_le_mul_of_nonneg_right hq hn,mul_le_mul_of_nonneg_left hk hp]

theorem charge_one (h₀ : RangeOK h r k) (hb : 0 ≤ B) (hd : dropped a h r k i s e w)
    (hq : q ≤ 14) (hp : 0 ≤ q)
    (hx : Expanded d (rootBall a h r k i e) 14 X (directPrice A B s)) :
    Expanded d (fourBalls a r) q X (exp (radiusFee w k q)*(exp A*B*exp (-3*(s:ℝ)))) := by
  have hc : Expanded d (fourBalls a r) q X
      (exp (q*(spanAt k s:ℝ))*directPrice A B s) := by
    apply expanded_linear (fun z => z) (by intros; rfl) (exp_pos _).le _ (expanded_weaker hq hx)
    intro j Y hY
    apply Expanded.relax (.single (spanAt k s+j) (supported_mono (recenter h₀ hd j) hY))
    rw [Nat.cast_add,mul_add,exp_add,mul_assoc]
  apply hc.relax
  rw [directPrice,mul_left_comm,mul_left_comm (exp (radiusFee w k q)),← exp_add,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (rate_pay h₀ hd hq hp)) (by positivity)

theorem pay_row (h₀ : RangeOK h r k) (hf : CutFlow a h r k w A B X D)
    (hc : Support a h r k A D) (hb : 0 ≤ B)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ D.radii t) (hq : q ≤ 14) (hp : 0 ≤ q) :
    Expanded d (fourBalls a r) q (∑ z ∈ D.sites t s, D.letter t s z)
      ((exp (radiusFee w k q)*(rateCost A B*k/2))*exp (-2*(s:ℝ))) := by
  have hh := expanded_sum (s := D.sites t s) (X := D.letter t s)
    (M := fun _ => exp (radiusFee w k q)*(exp A*B*exp (-3*(s:ℝ))))
    fun z hz => charge_one h₀ hb (hf.omitted t ht s hs z hz) hq hp (original_radius hf hc ht hs hz)
  apply hh.relax
  rw [Finset.sum_const,nsmul_eq_mul,mul_left_comm, mul_assoc (exp (radiusFee w k q))]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  exact (mul_le_mul_of_nonneg_right (drive_positions h₀ hf ht hs) (by positivity)).trans
    (at_radius (by have := h₀.large; omega) hb s)

theorem rate_sum (h₀ : RangeOK h r k) (hf : CutFlow a h r k w A B X D)
    (hc : Support a h r k A D) (hb : 0 ≤ B)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hq : q ≤ 14) (hp : 0 ≤ q) :
    Expanded d (fourBalls a r) q (pathH D t) (exp (radiusFee w k q)*(rateCost A B*k)) := by
  have hh := expanded_sum (s := D.radii t)
    (X := fun s => ∑ z ∈ D.sites t s, D.letter t s z)
    (M := fun s => (exp (radiusFee w k q)*(rateCost A B*k/2))*exp (-2*(s:ℝ)))
    fun _ hs => pay_row h₀ hf hc hb ht hs hq hp
  apply hh.relax
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (exp_geom _) (by unfold rateCost; positivity)).trans_eq
  ring

end TwoD.J
