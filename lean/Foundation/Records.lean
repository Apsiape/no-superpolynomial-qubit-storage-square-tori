import Interfaces
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

/- §12. The product is ordered. Tensor factors can be embedded into any
common real algebra. Nothing in the cancellation needs commuting factors. -/

theorem record_telescope (A : Type) [Ring A] (xs : List (A × A)) :
    (xs.map Prod.snd).prod + correction xs = (xs.map Prod.fst).prod := by
  induction xs with
  | nil => simp [correction]
  | cons p xs ih =>
    rcases p with ⟨u,m⟩
    simp only [correction, List.map_cons, List.prod_cons]
    rw [← ih, mul_add, sub_mul]
    abel

theorem selector_cases (xs : List Bool) :
    (xs.map bitMult).prod = 0 ∨ (xs.map bitMult).prod = (2:ℝ)^xs.length := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    cases b
    · simp [bitMult]
    · simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
      rcases ih with h|h <;> simp [h, bitMult, mul_comm]

theorem record_bound (m : ℕ) (bs : List Bool) (h : bs.length ≤ m) :
    |recordCoeff m bs| ≤ 1 + ((m:ℝ)+1)*2^m := by
  have hp : (2:ℝ)^bs.length ≤ 2^m := pow_le_pow_right₀ (by norm_num) h
  have hb := mul_le_mul_of_nonneg_left hp (show 0 ≤ (m:ℝ)+1 by positivity)
  have h0 : 0 ≤ ((m:ℝ)+1)*2^bs.length := by positivity
  unfold recordCoeff
  rcases selector_cases bs with hz|hz <;> rw [hz, abs_le] <;> constructor <;> linarith

theorem loss_probability (m : ℕ) (xs : List Bool) :
    (((m:ℝ)+1)⁻¹ * (recordCoeff m xs - 1/2)) = -(xs.map bitMult).prod / 2 := by
  unfold recordCoeff
  have hm : (m:ℝ)+1 ≠ 0 := by positivity
  field_simp
  ring

section Average
variable {A : Type} [Ring A] [Algebra ℝ A]

/-- Average a function of the orientation bits in chronological order. -/
def coinMean : ℕ → (List Bool → A) → A
  | 0, f => f []
  | n+1, f => (1/2 : ℝ) • (coinMean n (fun s => f (false :: s)) +
                             coinMean n (fun s => f (true :: s)))

def oriented : List (A × A) → List Bool → A
  | [], _ => 1
  | _ :: _, [] => 0
  | (u,e) :: xs, b :: bs => (if b then u else u+e) * oriented xs bs

theorem coin_mul (n : ℕ) (a : A) (f : List Bool → A) :
    coinMean n (fun bs => a * f bs) = a * coinMean n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [coinMean, ih, mul_smul_comm, mul_add]

theorem coin_scale (n : ℕ) (a : ℝ) (f : List Bool → A) :
    coinMean n (fun bs => a • f bs) = a • coinMean n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [coinMean, ih, smul_add, smul_smul]
    rw [mul_comm a]

def mixedPair (p : A × A) := (p.1, p.1 + (1/2:ℝ) • p.2)

theorem unweighted_product (xs : List (A × A)) :
    coinMean xs.length (oriented xs) = ((xs.map mixedPair).map Prod.snd).prod := by
  induction xs with
  | nil => simp [coinMean, oriented]
  | cons p xs ih =>
    rcases p with ⟨u,e⟩
    simp only [List.length_cons, coinMean, oriented, Bool.false_eq_true,
      ite_false, ite_true, coin_mul, ih, List.map_cons, List.prod_cons]
    change _ = (u + (1/2:ℝ) • e) * _
    rw [add_mul, add_mul, smul_mul_assoc]
    module

theorem selected_product (xs : List (A × A)) :
    coinMean xs.length (fun bs => (bs.map bitMult).prod • oriented xs bs) =
    (xs.map Prod.fst).prod := by
  induction xs with
  | nil => simp [coinMean, oriented]
  | cons p xs ih =>
    rcases p with ⟨u,e⟩
    simp only [List.length_cons, coinMean, List.map_cons, List.prod_cons, oriented,
      Bool.false_eq_true, ite_false, ite_true]
    have hf : bitMult false = 0 := rfl
    have ht : bitMult true = 2 := rfl
    simp only [hf, ht, zero_mul, zero_smul, mul_smul, ← mul_smul_comm (α := ℝ) _ u,
      coin_scale, coin_mul, ih]
    have h0 : coinMean (A := A) xs.length (fun _ => 0) = 0 := by
      simpa using coin_scale (A := A) xs.length 0 (fun _ => 0)
    rw [h0, zero_add, mul_smul_comm, smul_smul]
    norm_num

theorem coin_pointwise (n : ℕ) (f g : List Bool → A) (h : ∀ bs, f bs = g bs) :
    coinMean n f = coinMean n g := congrArg _ (funext h)

theorem coin_right (n : ℕ) (a : A) (f : List Bool → A) :
    coinMean n (fun bs => f bs * a) = coinMean n f * a := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [coinMean, ih, smul_mul_assoc, add_mul]

/-- Actual adjustment for the one-sided loss at a retained position.
The earlier prefix uses its actual orientation bits. Later retained
positions have independent bits. -/
def oneLoss (m : ℕ) (pre : List (A × A)) (e : A) (post : List (A × A)) :=
  coinMean pre.length fun bs =>
    (((m:ℝ)+1)⁻¹ * (recordCoeff m bs - 1/2)) •
      (oriented pre bs * e * coinMean post.length (oriented post))

theorem mean_loss (m : ℕ) (pre : List (A × A)) (e : A) (post : List (A × A)) :
    oneLoss m pre e post =
      (pre.map Prod.fst).prod * ((-1/2:ℝ) • e) *
        ((post.map mixedPair).map Prod.snd).prod := by
  unfold oneLoss
  simp_rw [loss_probability, unweighted_product]
  have h (w : ℝ) (x y : A) : (-w/2) • (x * e * y) =
      w • x * ((-1/2:ℝ) • e) * y := by
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul]
    congr 1
    ring
  simp_rw [h]
  rw [coin_right, coin_right, selected_product]

def losses (m : ℕ) (pre : List (A × A)) : List (A × A) → A
  | [] => 0
  | p :: ps => oneLoss m pre p.2 ps + losses m (pre ++ [p]) ps

theorem all_losses (m : ℕ) (pre xs : List (A × A)) :
    losses m pre xs = (pre.map Prod.fst).prod * correction (xs.map mixedPair) := by
  induction xs generalizing pre with
  | nil => simp [losses, correction]
  | cons p xs ih =>
    rcases p with ⟨u,e⟩
    rw [losses, mean_loss, ih, List.map_append, List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    change _ = _ * correction ((u,u+(1/2:ℝ) • e) :: _)
    rw [correction, mul_add, ← mul_assoc, ← mul_assoc]
    rw [show u - (u + (1/2:ℝ) • e) = (-1/2:ℝ) • e by module]

theorem cancel_record (m : ℕ) (xs : List (A × A)) :
    coinMean xs.length (oriented xs) + losses m [] xs = (xs.map Prod.fst).prod := by
  rw [unweighted_product, all_losses]
  simp only [List.map_nil, List.prod_nil, one_mul, record_telescope]
  rw [List.map_map]
  rfl

end Average

/- The two one-sided sectors and the exterior remainder. -/
theorem flag_nonneg {z : ℝ} (hz : 0 ≤ z) (hs : z < 1/8) : 0 ≤ flagQ z := by
  exact div_nonneg (by linarith) (by linarith)

theorem flag_balance {z : ℝ} (hz : 0 ≤ z) :
    flagQ z * (1+z) = 1-4*z := by
  unfold flagQ
  exact div_mul_cancel₀ _ (by linarith)

theorem exterior_margin {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ (1 - 2*(1-4*z)) + flagQ z * (1-z) := by
  apply nonneg_of_mul_nonneg_left _ (show 0 < 1+z by linarith)
  rw [add_mul, mul_right_comm (flagQ z), flag_balance hz]
  nlinarith [sq_nonneg z]

theorem flag_sectors (z : ℝ) (hz : 0 ≤ z) (hs : z < 1/8)
    (T U : Op ι) (hT : T.PosSemidef) (h : Close z U T) :
    (slack z T U).PosSemidef ∧ (remainder z T U).PosSemidef ∧
    flagQ z • U + slack z T U = (1-4*z) • T ∧
    slack z T U + remainder z T U = (4*z) • T := by
  have hq := flag_nonneg hz hs
  rcases h with ⟨lo, hi⟩
  unfold lePSD at lo hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [smul_sub, smul_smul, flag_balance hz, slack] using hi.smul hq
  · have hp := (lo.smul hq).add (hT.smul (exterior_margin hz))
    convert hp using 1
    unfold remainder
    module
  · unfold slack
    abel
  · unfold slack remainder
    module

theorem six_cost (E : Type) [NormedAddCommGroup E] (u v x y z w : E) (b : ℝ)
    (h1 : ‖u-x‖ ≤ b) (h2 : ‖x-y‖ ≤ 2*b) (h3 : y = z)
    (h4 : ‖z-w‖ ≤ 2*b) (h5 : ‖w-v‖ ≤ b) : ‖u-v‖ ≤ 6*b := by
  subst z
  simp only [← dist_eq_norm] at *
  linarith [dist_triangle u x v, dist_triangle x y v, dist_triangle y w v]

theorem block_count (a b : ℕ) (v : Fin 5 → ℕ × ℕ)
    (h : ∀ i, a ≤ (v i).1 ∧ (v i).1 ≤ a+8 ∧ b ≤ (v i).2 ∧ (v i).2 ≤ b+8) :
    ¬Function.Injective (fun i => ((v i).1 / 100, (v i).2 / 100)) := by
  intro inj
  let f : Fin 5 → Fin 2 × Fin 2 := fun i =>
    (⟨(v i).1 / 100 - a / 100, by have := h i; omega⟩,
     ⟨(v i).2 / 100 - b / 100, by have := h i; omega⟩)
  have hf : Function.Injective f := by
    intro i j hij
    have hi := h i
    have hj := h j
    have he := congrArg (fun p => p.1.val) hij
    have hg := congrArg (fun p => p.2.val) hij
    dsimp [f] at he hg
    apply inj
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  have hc := Fintype.card_le_of_injective f hf
  norm_num at hc

end TwoD
