import LaneX.Branches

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
set_option maxHeartbeats 600000
variable {X Y : Op ι} {u k : ℕ} {a : Axes S} {W : ChartTable d} {E : ℝ → ℝ}

/- All logarithmic bounds are in natural units. -/
structure Controlled (C : ℝ) (X : Op ι) : Prop where
  unit : IsUnit X
  upper : ‖X‖ ≤ exp C
  lower : ‖X⁻¹‖ ≤ exp C

theorem controlled_mul (hx : Controlled A X) (hy : Controlled B Y) :
    Controlled (A+B) (X*Y) := by
  refine ⟨hx.unit.mul hy.unit,?_,?_⟩
  · rw [exp_add]
    exact (norm_mul_le _ _).trans (mul_le_mul hx.upper hy.upper (by positivity) (by positivity))
  · rw [Matrix.mul_inv_rev,add_comm,exp_add]
    exact (norm_mul_le _ _).trans (mul_le_mul hy.lower hx.lower (by positivity) (by positivity))

theorem raise_control (hx : Controlled A X) (ha : A ≤ B) : Controlled B X :=
  ⟨hx.unit,hx.upper.trans (exp_le_exp.mpr ha),hx.lower.trans (exp_le_exp.mpr ha)⟩

theorem unit_controlled (hx : IsUnit X) : ∃ A, Controlled A X := by
  refine ⟨‖X‖+‖X⁻¹‖,hx,?_,?_⟩ <;>
    linarith [add_one_le_exp (‖X‖+‖X⁻¹‖),norm_nonneg X,norm_nonneg X⁻¹]

theorem control_one (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] {C : ℝ} (hc : 0 ≤ C) :
    Controlled C (1 : Op ι) := by
  refine ⟨isUnit_one,?_,?_⟩ <;> simpa using one_le_exp_iff.mpr hc

theorem matrix_exp_norm [Nonempty ι] (X : Op ι) : ‖NormedSpace.exp X‖ ≤ exp ‖X‖ := by
  have he := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X
  rw [← he.tsum_eq]
  refine tsum_of_norm_bounded (TwoD.B.exp_sum ‖X‖) fun m => ?_
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (m.factorial:ℝ)⁻¹),div_eq_mul_inv,mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_pow_le X m) (by positivity)

theorem boltz_control [Nonempty ι] (hx : X.IsHermitian) (hb : ‖X‖ ≤ C) :
    Controlled C (boltz (1/2) X) := by
  have he : ‖(-(1/2):ℝ) • X‖ ≤ C := by
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith [norm_nonneg X]
  refine ⟨(boltz_pd hx _).isUnit,(matrix_exp_norm _).trans (exp_le_exp.mpr he),?_⟩
  have eq (X : Op ι) : (NormedSpace.exp X)⁻¹ = NormedSpace.exp (-X) := by
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.exp_add_of_commute X (-X) (Commute.refl X).neg_right,add_neg_cancel,
      NormedSpace.exp_zero]
  rw [boltz,eq]
  exact (matrix_exp_norm _).trans (exp_le_exp.mpr (by rwa [norm_neg]))

def fuel (E : ℝ → ℝ) (J : ℝ) (z : ℕ) :=
  1 + 1200*|E 1| + 53000*z*|J|

def reserve (E : ℝ → ℝ) (J : ℝ) (z h : ℕ) := fuel E J z * (h:ℝ)^2

theorem reserve_nn (E : ℝ → ℝ) (J : ℝ) (z h : ℕ) : 0 ≤ reserve E J z h := by
  unfold reserve fuel; positivity

theorem vertex_card (hh : 0 < h) (g : Mesh L n h) (i : Torus n) :
    (vertex g i).card ≤ 53000*h^2 := by
  let v := Finset.range (80*h+1)
  have ht := polar_count (s := vertex g i) (R := v) (T := v) (o := corner g i)
    (fun x hx => ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (vertex_dist hx)),
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((d_le_R _ _).trans (vertex_dist hx)))⟩)
  dsimp only [v] at ht
  rw [Finset.card_range] at ht
  nlinarith [Nat.mul_le_mul_left h (show 1 ≤ h from hh)]

theorem block_control (hs : Sheet d₀ r J z F) (hh : 0 < h)
    {i : Torus n} {v : Finset (Torus L)} (hv : v ⊆ vertex g i) (E : ℝ → ℝ) :
    Controlled (reserve E J z h) (boltz (1/2) (insideH F v)) := by
  letI := config_ne e
  apply boltz_control (part_herm F _)
  let p := fun j => (F.supp j).Nonempty ∧ F.supp j ⊆ v
  apply (part_bound hs p).trans
  letI : DecidablePred p := fun j => Classical.propDecidable (p j)
  have hm : (Finset.univ.filter p).card ≤ 53000*h^2*z := by
    apply le_trans _ (Nat.mul_le_mul_right z (vertex_card hh g i))
    apply touches_bound hs
    intro j hj
    obtain ⟨⟨x,hx⟩,hs'⟩ := (Finset.mem_filter.mp hj).2
    exact ⟨x,hx,hv (hs' hx)⟩
  have hr : ((Finset.univ.filter p).card : ℝ) ≤ 53000*(h:ℝ)^2*z := by exact_mod_cast hm
  apply (mul_le_mul_of_nonneg_right hr (abs_nonneg J)).trans
  unfold reserve fuel
  rw [show 53000*(h:ℝ)^2*z*|J| = 53000*z*|J| *(h:ℝ)^2 by ring]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

end TwoD.X
