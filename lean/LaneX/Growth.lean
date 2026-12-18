import LaneX.Tables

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
variable {a : Axes S} {u k i R D : ℕ} {T : ℝ} {W : ChartTable d} {E : ℝ → ℝ}

def growthCost (E : ℝ → ℝ) (q : ℝ) :=
  2*(q+1+8*lowPrice E+32*highPrice E (q+8*lowPrice E))

def Spreads (a : Axes S) (q A : ℝ) (V : Alg d) :=
  ∀ (R D i : ℕ) (X : Alg d), Supported d (envelope a R D i) X →
    Expanded d (envelope a R D) q (similarity V X) (exp (A*((i:ℝ)+1))*‖X‖)

structure Growth (a : Axes S) (P : ℝ → ℝ) (V : Alg d) : Prop where
  unit : IsUnit V
  rate : ∀ q, 1 ≤ q → 1 ≤ P q
  acts : ∀ q, 1 ≤ q → Spreads a q (P q) V

theorem project_smaller {p : S → ℕ} {X : Alg d}
    (hp : Projected p X C A Q) (hle : q ≤ Q) : Projected p X C A q := by
  obtain ⟨I,hi,f,w,Y,he,h₁,h₂,h₃⟩ := hp
  refine ⟨I,hi,f,w,Y,he,h₁,h₂,?_⟩
  intro m
  apply le_trans _ (h₃ m)
  apply Finset.sum_le_sum
  intro i _
  split
  · dsimp only
    gcongr
  · exact le_rfl

theorem table_cost (hw : Listed a h u k E W) (hq : 1 ≤ q) :
    0 ≤ lowPrice E ∧ 0 ≤ highPrice E (q+8*lowPrice E) ∧ 1 ≤ growthCost E q := by
  have hc : 0 ≤ lowPrice E := mul_nonneg (by norm_num) (hw.pos 1 zero_le_one)
  have hd : 0 ≤ highPrice E (q+8*lowPrice E) :=
    mul_nonneg (by norm_num) (hw.pos _ (by linarith))
  exact ⟨hc,hd,by unfold growthCost; linarith⟩

theorem cost_transfer (hw : Listed a h u k E W) (hq : 1 ≤ q) (ht : T ∈ Set.Icc (0:ℝ) 1)
    (i : ℕ) {X Y : Alg d} (hy : Supported d a.active Y)
    (hx : Expansion (pairAxes a R D) (2*i) q
      (2*‖X‖ * exp (layerCost (2*i) (lowPrice E) (highPrice E (q+8*lowPrice E))*T)) Y) :
    Expanded d (envelope a R D) q Y (exp (growthCost E q * ((i:ℝ)+1))*‖X‖) := by
  obtain ⟨hc,hd,hg⟩ := table_cost hw hq
  let p := q+1+8*lowPrice E+32*highPrice E (q+8*lowPrice E)
  have hm : q+1+8*lowPrice E*T+32*highPrice E (q+8*lowPrice E)*T ≤ p := by
    unfold p
    have := ht.2
    nlinarith
  apply (axis_expanded hy hx).relax
  apply (envelope_cost hq hd ht.1 hm _ (norm_nonneg _)).trans
  change exp (p * (↑(2*i:ℕ) + 1))*‖X‖ ≤ exp (2*p * ((i:ℝ)+1))*‖X‖
  have hp : 0 ≤ p := by unfold p; linarith
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [Real.exp_le_exp,Nat.cast_mul,Nat.cast_ofNat]
  linarith

theorem project_at_time (hw : Listed a h u k E W) (hq : 1 ≤ q) (ht : T ∈ Set.Icc (0:ℝ) 1)
    {t : ℝ} (hu : t ∈ Set.Ioo 0 T) (v : Bool) (R D : ℕ) :
    Projected (axes a v R D) (driveSum W t) (lowPrice E) (highPrice E (q+8*lowPrice E))
      (q+8*lowPrice E*T) := by
  have hc := (table_cost hw hq).1
  exact project_smaller (table_projected hw ⟨hu.1.le,hu.2.le.trans ht.2⟩ v R D
    (by linarith : 0 ≤ q+8*lowPrice E)) (by nlinarith [ht.2])

theorem table_growth (hw : Listed a h u k E W) (ht : T ∈ Set.Icc (0:ℝ) 1) :
    Growth a (growthCost E) (leftFlow (driveSum W) T) ∧
    Growth a (growthCost E) (leftFlow (driveSum W) T)⁻¹ := by
  have hh := drive_cont hw
  have hs := left_supported hh (drive_support hw) T
  have hu := left_unit hh T
  have hi := supported_inverse hu hs
  have hm (q) (hq : 1 ≤ q) := (table_cost hw hq).2.2
  have hui : IsUnit (leftFlow (driveSum W) T)⁻¹ := IsUnit.of_mul_eq_one _ (inv_l hu)
  have hrev : ((leftFlow (driveSum W) T)⁻¹)⁻¹ = leftFlow (driveSum W) T :=
    Matrix.inv_eq_left_inv (inv_r hu)
  refine ⟨⟨hu,hm,?_⟩,⟨hui,hm,?_⟩⟩
  · intro q hq R D i X hx
    obtain ⟨hc,hd,_⟩ := table_cost hw hq
    have ht' := support_right hc hd hq ht.1 hh.neg (fun t hu =>
      ⟨projected_neg (project_at_time hw hq ht hu true R D),
       projected_neg (project_at_time hw hq ht hu false R D)⟩)
       (supported_mono (axis_zone a R D i) hx)
    rw [right_inv hh.neg,neg_neg,← left_inv hh] at ht'
    exact cost_transfer hw hq ht i (support_pair (support_pair hi
      (supported_mono (Finset.filter_subset _ _) hx)) hs) ht'
  · intro q hq R D i X hx
    rw [similarity_apply,hrev]
    obtain ⟨hc,hd,_⟩ := table_cost hw hq
    have ht' := support_left hc hd hq ht.1 hh (fun t hu =>
      ⟨project_at_time hw hq ht hu true R D,project_at_time hw hq ht hu false R D⟩)
       (supported_mono (axis_zone a R D i) hx)
    exact cost_transfer hw hq ht i (support_pair (support_pair hs
      (supported_mono (Finset.filter_subset _ _) hx)) hi) ht'

def composeRate (P Q : ℝ → ℝ) (q : ℝ) := P (Q q) + Q q

theorem growth_mul {P Q : ℝ → ℝ} {X Y : Alg d}
    (hx : Growth a P X) (hy : Growth a Q Y) : Growth a (composeRate P Q) (X*Y) := by
  refine ⟨hx.unit.mul hy.unit,fun q hq => ?_,?_⟩
  · unfold composeRate
    linarith [hy.rate q hq,hx.rate _ (hy.rate q hq)]
  · intro q hq R D i Z hz
    rw [similarity_pair hx.unit hy.unit]
    have he := TwoD.J.expanded_linear (E := envelope a R D) (b := q) (similarity Y)
      (map_add _) (exp_pos (Q q)).le (fun j W hw => by
        have h₁ := hy.acts q hq R D j W hw
        rw [mul_add,mul_one,Real.exp_add, mul_comm (exp _)] at h₁
        rwa [← mul_assoc]) (hx.acts _ (hy.rate q hq) R D i Z hz)
    apply he.relax
    rw [← mul_assoc,← Real.exp_add]
    have : 0 ≤ Q q := zero_le_one.trans (hy.rate q hq)
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [Real.exp_le_exp,composeRate]
    nlinarith [Nat.cast_nonneg (α := ℝ) i]

theorem growth_weaken {P : ℝ → ℝ} {X : Alg d}
    (hx : Growth a P X) (hq : 1 ≤ q) (ha : P q ≤ A) : Spreads a q A X := by
  intro R D i Z hz
  exact (hx.acts q hq R D i Z hz).relax (by gcongr)

end TwoD.X
