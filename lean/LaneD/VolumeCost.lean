import LaneD.GibbsCost
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

open TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {b : Bounds} {β : ℝ} {h : Interaction d}

/-- Empty supports are scalar offsets. Only nonempty supports cost incidence. -/
theorem energy_cost (hb : Bounded b β h) :
    ‖β • energy (stripped h)‖ ≤ (Fintype.card S : ℝ) * (b.I₀ * b.J₀) := by
  have hJ : 0 ≤ b.J₀ := zero_le_one.trans b.hJ
  let w (i : Fin h.count) (x : S) : ℝ := if x ∈ h.supp i then b.J₀ else 0
  have hn (i x) : 0 ≤ w i x := by unfold w; split <;> first | assumption | exact le_rfl
  have hi (i : Fin h.count) : ‖β • (stripped h).term i‖ ≤ ∑ x, w i x := by
    rcases (h.supp i).eq_empty_or_nonempty with he|⟨x,hx⟩
    · rw [stripped_clean h i he,smul_zero,norm_zero]
      exact Finset.sum_nonneg fun x _ => hn i x
    · have ht : (stripped h).term i = h.term i := by
        simp [stripped,prune,factorAt,show (h.supp i).Nonempty from ⟨x,hx⟩]
      rw [ht]
      exact (hb.2 i).2.trans ((show b.J₀ = w i x by simp [w,hx]).le.trans
        (Finset.single_le_sum (f := w i) (fun y _ => hn i y) (Finset.mem_univ x)))
  rw [energy,Finset.smul_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hi i).trans ?_)
  change (∑ i : Fin h.count, ∑ x, w i x) ≤ _
  rw [Finset.sum_comm]
  have hs (x : S) : ∑ i, w i x ≤ b.I₀ * b.J₀ := by
    simp only [w,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hb.1 x).2) hJ
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) fun x _ => hs x

theorem dimension_cost (hb : Bounded b β h) :
    Real.log (Fintype.card (Config d)) ≤ (Fintype.card S : ℝ) * b.d₀ := by
  let := config_ne d
  have hc : Fintype.card (Config d) ≤ (b.d₀+1)^(Fintype.card S) := by
    rw [show Fintype.card (Config d) = ∏ x, Fintype.card (Local d x) from Fintype.card_pi]
    have hx (x : S) : Fintype.card (Local d x) ≤ b.d₀ + 1 := by
      change Fintype.card (Fin (d.dim x)) ≤ _
      rw [Fintype.card_fin]
      exact Nat.le_succ_of_le (hb.1 x).1
    simpa using Finset.prod_le_prod (s := Finset.univ) fun x _ => hx x
  have hr := Real.log_le_log (show 0 < (Fintype.card (Config d) : ℝ) by positivity)
    (Nat.cast_le (α := ℝ) |>.mpr hc)
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_add,Nat.cast_one] at hr
  exact hr.trans (mul_le_mul_of_nonneg_left
    (by simpa using Real.log_le_sub_one_of_pos (show (0:ℝ) < b.d₀ + 1 by positivity))
    (Nat.cast_nonneg _))

def budgetCoeff (b : Bounds) := 2 * (b.I₀ * b.J₀) + b.d₀ + 1

theorem budgetCoeff_pos (b : Bounds) : 0 < budgetCoeff b := by
  have hj : 0 < b.J₀ := zero_lt_one.trans_le b.hJ
  unfold budgetCoeff
  positivity

theorem volume_cost [Nonempty κ] (hb : Bounded b β h)
    (hd : Fintype.card κ ≤ 2 ^ Fintype.card S)
    {X : Op (Config d × κ)} (hx : X.PosDef) (ht : trace X = 1) :
    relEnt X (thermalJoint κ β (energy h)) ≤ budgetCoeff b * Fintype.card S := by
  let := config_ne d
  have hs : thermalJoint κ β (energy (stripped h)) = thermalJoint κ β (energy h) := by
    obtain ⟨r,hr⟩ := strip_shift h
    rw [thermalJoint,hr,gibbs_shift,thermalJoint]
  have ha : Real.log (Fintype.card κ) ≤ Fintype.card S := by
    have hh := Real.log_le_log (show 0 < (Fintype.card κ : ℝ) by positivity)
      (Nat.cast_le (α := ℝ) |>.mpr hd)
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at hh
    apply hh.trans
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by
      linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)])
  rw [← hs]
  refine (joint_cost (energy_hermitian (stripped h)) β hx ht).trans ?_
  unfold budgetCoeff
  linarith [energy_cost hb,dimension_cost hb]

end TwoD.D
