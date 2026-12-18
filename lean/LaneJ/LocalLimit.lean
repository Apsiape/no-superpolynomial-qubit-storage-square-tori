import LaneJ.Win
import LaneJ.Together

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {L n h k r : ℕ} {g : Mesh L n h} {d : Sites (Torus L)} {i : Torus n}
    {f : Frame d n} {b : Bool} {G₀ F P : Alg d} {A B H δ : ℝ}
    {T : Trial d} {m : Auxiliary d}
open Real
set_option maxHeartbeats 1800000

variable {Q q : ℝ}

theorem junction_top : Tendsto junctionWidth atTop atTop :=
  collar_top.comp (tendsto_natCast_atTop_atTop (R := ℝ))

theorem width_bound : ∀ᶠ h : ℕ in atTop, 10*junctionWidth h ≤ h := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually (radius_small 10),eventually_gt_atTop (0:ℕ)] with h h₁ h₂
  have hm : 0 < (h:ℝ) := by exact_mod_cast h₂
  have he : 10*(junctionWidth h:ℝ) ≤ h := by
    change 10*(collar h:ℝ) ≤ h
    exact h₁.trans ((log_le_sub_one_of_pos hm).trans (by linarith))
  exact_mod_cast he

theorem local_limit (Q : ℝ) (hq : 0 < q) :
    Tendsto (fun h : ℕ => localErr (correctionErr Q q (junctionWidth h)) (junctionWidth h))
      atTop (𝓝 0) := by
  have ht := ((tiny_limit 21 (show (0:ℝ) < 50 by norm_num)).comp junction_top).add
    ((tiny_limit Q hq).comp junction_top)
  rw [zero_add] at ht
  exact ht

theorem prepared_eventually (ha : 0 ≤ A) (hb : 1 ≤ B) (hQ : 0 ≤ Q) (hq : 0 < q) :
    ∀ᶠ h : ℕ in atTop,
      Prepared h (junctionWidth h) A B (correctionErr Q q (junctionWidth h)) := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp junction_top
  filter_upwards [junction_top.eventually (eventually_ge_atTop 100),width_bound,
    ht.eventually (eventually_ge_atTop (rateCost A B)),viable_late (historyRate A B),
    (local_limit Q hq).eventually (ge_mem_nhds (show (0:ℝ) < 1/8 by norm_num))]
    with h h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁,h₂,h₃,ha,hb,by unfold correctionErr; positivity,h₅,h₄⟩

def assembledError (A B Q q : ℝ) (h : ℕ) :=
  totalErr A B h (junctionWidth h) (correctionErr Q q (junctionWidth h))

theorem eta_nonnegative (hQ : 0 ≤ Q) (h : ℕ) : 0 ≤ assembledError A B Q q h := by
  unfold assembledError totalErr lateCharge localErr correctionErr fastErr
  positivity

theorem eta_late (A B Q : ℝ) (hq : 0 < q) :
    Tendsto (assembledError A B Q q) atTop (𝓝 0) := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hu := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_sqrt_atTop.comp ht))
  have hx := (second_decay (fun h => collar h) (fun h => ⟨by positivity,le_rfl⟩)
    (localCost A B)).comp ht
  have hy := (((local_limit Q hq).const_mul 6).add hu).add hx
  rw [mul_zero,zero_add,zero_add] at hy
  unfold assembledError totalErr lateCharge
  simp only [Function.comp_def] at hy
  simp only [mul_assoc,← exp_add]
  convert hy using 1
  funext h
  rw [sub_eq_add_neg,mul_assoc 2 (localCost A B)]
  rfl

end TwoD.J
