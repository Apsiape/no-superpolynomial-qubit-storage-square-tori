import LaneD.Thin
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.B TwoD.X
open TwoD.J (Mesh vertex volume)
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {F : Interaction e}
variable {d₀ z : ℕ} {r J β C q y : ℝ}

open Real
def barSpin (g : Mesh L n h) (F : Interaction e) (i : Torus n) :=
  leftFlow (barGen g F i 0) 1

theorem mesh_herm (g : Mesh L n h) (F : Interaction e) (t : ℝ) :
    (meshH g F t).IsHermitian := segment_herm (ground_herm ..) (removed_herm ..) _

theorem bar_cont (g : Mesh L n h) (F : Interaction e) (i : Torus n) :
    Continuous (barGen g F i 0) :=
  (projectOnto e (shellAt g i)).continuous.comp
    (cut_integral_cont (by unfold meshH; fun_prop) (mesh_herm g F) _ (by norm_num))

theorem bar_skew (g : Mesh L n h) (F : Interaction e) (i : Torus n) (t : ℝ) :
    (barGen g F i 0 t)ᴴ = -barGen g F i 0 t := by
  change (averageOut (shellAt g i)ᶜ (cutIntegral 0 (meshH g F t) (rimTerm g F i)))ᴴ =
    -averageOut _ (cutIntegral 0 (meshH g F t) (rimTerm g F i))
  rw [avg_adj,← generator_A (mesh_herm ..),cut_skew (mesh_herm ..) (rim_herm ..),avg_neg]

theorem bar_unitary (g : Mesh L n h) (F : Interaction e) (i : Torus n) :
    barSpin g F i ∈ Matrix.unitaryGroup (Config e) ℂ :=
  left_unitary (bar_cont ..) (bar_skew g F i) _

theorem bar_sup (g : Mesh L n h) (F : Interaction e) (i : Torus n) (t : ℝ) :
    Supported e (blockAt g i) (barGen g F i 0 t) :=
  supported_mono (shell_inc ..) (project_support ..)

theorem bar_local (g : Mesh L n h) (F : Interaction e) (i : Torus n) :
    Supported e (blockAt g i) (barSpin g F i) :=
  left_supported (bar_cont ..) (bar_sup g F i) _

theorem tiny_compare {A Y : ℝ → Op ι} (ha : Continuous A) (hy : Continuous Y)
    (hu : ∀ t, leftFlow A t ∈ unitary _) (hh : 0 < h) (hq : 0 ≤ q)
    (he : ∀ t ∈ Icc (0:ℝ) 1, ‖Y t - A t‖ ≤ exp (-(q+1)*h)) :
    ‖leftFlow Y 1 - leftFlow A 1‖ ≤ exp (-q*h) := by
  apply (unitary_compare ha hy (exp_pos _).le hu (fun t ht => he t (by simpa using ht))).1.trans
  rw [abs_one,mul_one]
  apply (exp_small (exp_pos _).le (exp_le_one_iff.mpr (by
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)))).trans
  rw [← exp_add,exp_le_exp]
  linarith [show (1:ℝ) ≤ h by exact_mod_cast hh]

theorem bar_close (hf : Thin g F C) (hh : 0 < h) (hq : 0 ≤ q)
    (hc : q+1 ≤ C) (i : Torus n) :
    ‖spin (rimBase g F i) (rimTerm g F i) - barSpin g F i‖ ≤ exp (-q*h) := by
  refine tiny_compare (bar_cont ..) (genA_cont (rim_base_herm ..) (rim_herm ..))
    (left_unitary (bar_cont ..) (bar_skew g F i)) hh hq ?_
  intro t ht
  rw [genA,generator_A (segment_herm (rim_base_herm ..) (rim_herm ..) _)]
  exact (hf i t ht 0 (Or.inl rfl)).1.trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hc) (Nat.cast_nonneg _)))

end TwoD.D
