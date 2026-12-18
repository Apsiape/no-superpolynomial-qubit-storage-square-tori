import LaneX.Marks
import LaneX.Exact

noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.X
open TwoD.B TwoD.J

set_option linter.unusedSectionVars false

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {F : Interaction e}
variable {d₀ z m : ℕ} {r J β C c A B H Q q : ℝ} {t : PerRates}

open Real
set_option maxHeartbeats 1200000
variable {u N : ℝ}

theorem tail_nn : 0 ≤ tailMass := MeasureTheory.integral_nonneg farMass_nn

def charge (r J : ℝ) (z : ℕ) :=
  1 + 2*flowRate r J z + exp 1 * (2*density r J z)*tailMass

theorem charge_bounds (r J : ℝ) (z : ℕ) :
    1 ≤ charge r J z ∧ 2*flowRate r J z ≤ charge r J z ∧
    exp 1 * (2*density r J z)*tailMass ≤ charge r J z := by
  have := rate_nn r J z
  have hg := density_nn r J z
  have ht := tail_nn
  have hp : 0 ≤ exp 1 * (2*density r J z)*tailMass := by positivity
  unfold charge
  constructor
  · linarith
  constructor <;> linarith

def schedule (d₀ : ℕ) (r J : ℝ) (z : ℕ) : PerRates :=
  let a := charge r J z
  ⟨a,a+5,1/8,fraction d₀ r J z a,lt_of_lt_of_le zero_lt_one (charge_bounds r J z).1,
    by linarith,by norm_num,by unfold fraction; positivity⟩

theorem series_bound (hs : seriesRatio (schedule d₀ r J z) N h ≤ 1/2) :
    N ≤ exp (5*h) := by
  change N * exp (-(charge r J z+5-charge r J z)*(h:ℝ)) ≤ _ at hs
  rw [show charge r J z+5-charge r J z = 5 by ring,neg_mul,Real.exp_neg,← div_eq_mul_inv] at hs
  exact (div_le_iff₀ (Real.exp_pos _)).mp (hs.trans (by norm_num)) |>.trans_eq (one_mul _)

theorem sqrt_price (ha : 1 ≤ A) (h : ℕ) :
    Real.sqrt (small A h * ceilingAt h) ≤ exp (-(2*A+10)*h) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨(exp_pos _).le,?_⟩
  unfold small ceilingAt strength
  rw [pow_two,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  nlinarith [Nat.cast_nonneg (α := ℝ) h]

theorem fast_price (hl : Large d₀ r J z h) (g : Mesh L n h) :
    exp 1 * ((Fintype.card (Torus n):ℝ)*(exp (charge r J z*h) *
      (Real.sqrt (small (charge r J z) h * ceilingAt h)*exp 1)*nearMass (1/2))) ≤
      fastTail (schedule d₀ r J z) (volume L) h := by
  let a := charge r J z
  have ha : 1 ≤ a := (charge_bounds r J z).1
  have hv := hl.size
  have hh : (1:ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have h₁ := Real.exp_le_exp.mpr hh
  have hn := nodes_le g (by omega)
  have hm := hl.moment
  have hr : 0 ≤ nearMass (1/2) := MeasureTheory.integral_nonneg fun _ => by positivity
  have hy : 0 ≤ volume L := by unfold volume; positivity
  have hs := sqrt_price ha h
  change exp 1 * (_ * (exp (a*h) * (Real.sqrt (small a h*ceilingAt h)*exp 1)*nearMass (1/2))) ≤
    a*volume L*exp (-(a+5)*h)
  calc
    _ ≤ exp h * (volume L * (exp (a*h)*(exp (-(2*a+10)*h)*exp h)*exp h)) := by gcongr
    _ = volume L * exp ((h:ℝ)+(a*h+(-(2*a+10)*h+h)+h)) := by
      simp only [Real.exp_add]
      ring
    _ ≤ a*volume L*exp (-(a+5)*h) := by
      apply mul_le_mul (le_mul_of_one_le_left hy ha) _ (exp_pos _).le (mul_nonneg (zero_le_one.trans ha) hy)
      rw [Real.exp_le_exp]
      linarith

theorem slow_price (hs : Sheet d₀ r J z F) (hh : 0 < h) (g : Mesh L n h) :
    exp 1 * (∑ i, exp (charge r J z*volume L)*(2*‖root g F i‖) *
      perTailRate (cutoff d₀ r J z (charge r J z) h) * tailMass) ≤
    slowTail (schedule d₀ r J z) (volume L) h := by
  let a := charge r J z
  let T := cutoff d₀ r J z a h
  have hv : 0 ≤ volume L := by unfold volume; positivity
  have ht := tail_nn
  have hp : 0 ≤ perTailRate T := (exp_pos _).le
  have hd := density_nn r J z
  have he : exp (a*volume L)*perTailRate T = exp (a*volume L-1/8*exp T) := by
    rw [perTailRate,← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ exp 1 * (∑ _i : Torus n, exp (a*volume L)*(2*(density r J z*h))*perTailRate T*tailMass) := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      apply Finset.sum_le_sum
      intro i _
      have := root_bound hs hh g i
      change exp (a*volume L)*(2*‖root g F i‖)*perTailRate T*tailMass ≤ _
      gcongr
    _ = exp 1 * (2*density r J z)*tailMass * (Fintype.card (Torus n)* (h:ℝ)) *
        (exp (a*volume L)*perTailRate T) := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      ring
    _ ≤ a*volume L*exp (a*volume L-1/8*exp T) := by
      rw [he]
      have h₁ := (charge_bounds r J z).2.2
      have h₂ := vertices_count g hh
      have h₃ : 0 ≤ a := zero_le_one.trans (charge_bounds r J z).1
      exact mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (by positivity) h₃) (exp_pos _).le

theorem per_letters_at (hs : Sheet d₀ r J z F) (hl : Large d₀ r J z h)
    (g : Mesh L n h) (hn : seriesRatio (schedule d₀ r J z) (volume L) h ≤ 1/2)
    (hu : u ∈ Set.Icc (0:ℝ) 1) :
    PerLetters (schedule d₀ r J z) h (leftFlow (summed g F) u) (uncut g F u - summed g F u) := by
  let p := (Fintype.equivFin (Torus n)).symm
  let a := charge r J z
  have h₁ := (charge_bounds r J z).1
  have h₂ := (charge_bounds r J z).2.1
  have hh : 0 < h := by have := hl.size; omega
  refine ⟨Fintype.card (Torus n),stepH g F u,fun j => root g F (p j),fun j => shellAt g (p j),
    1/2,cutoff d₀ r J z a h,exp (a*h),gain a h,ceilingAt h,small a h,exp (a*volume L),
    step_herm _ _ _,by norm_num,(exp_pos _).le,(exp_pos _).le,small_le h₁ h,
    sum_condition hs hh g hu h₂,?_,?_,fast_price hl g,?_⟩
  · rw [uncut_eq,summed,← Finset.sum_sub_distrib]
    exact (Equiv.sum_comp p (fun i => cutIntegral (1/2) (stepH g F u) (root g F i) - perGen g F i u)).symm
  · exact fun j => protect_root hs hl h₁ h₂ (series_bound hn) g hu _
  · exact (congrArg (exp 1 * ·) (Equiv.sum_comp p (fun i => exp (a*volume L)*(2*‖root g F i‖) *
      perTailRate (cutoff d₀ r J z a h) * tailMass))).le.trans (slow_price hs hh g)

theorem frame_letters (hs : Sheet d₀ r J z F) (hβ : 0 < β)
    (hl : Large d₀ r (β*J) z h) (g : Mesh L n h) (b : Base g e) :
    LettersAt (raw g b F β) (schedule d₀ r (β*J) z) h :=
  fun hn _ _ hu => per_letters_at (scale_sheet hs hβ) hl g hn hu

end TwoD.X
