import LaneD.BarProduct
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
theorem per_diff (hf : Thin g F C) (i : Torus n) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖filterPath (rimBase g F i) (rimTerm g F i) t - perGen g F i t‖ ≤ exp (-C*h) := by
  have he : perGen g F i t = -barGen g F i (1/2) (1-t) := by
    rw [perGen,root,cut_neg (step_herm ..),map_neg]
    rfl
  rw [he,filterPath,genB,generator_B (segment_herm (rim_base_herm ..) (rim_herm ..) _),
    neg_sub_neg,norm_sub_rev]
  exact (hf i (1-t) ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩ (1/2) (Or.inr rfl)).1

theorem filter_compare {A Y : ℝ → Op ι} (ha : Continuous A) (hy : Continuous Y)
    (hh : 0 < h) (hq : 0 ≤ q) {D : ℝ} (hd : 0 ≤ D) (hc : q+3*D+1 ≤ C)
    (hn : ∀ t, ‖A t‖ ≤ D*h) (he : ∀ t ∈ Icc (0:ℝ) 1, ‖Y t - A t‖ ≤ exp (-C*h)) :
    ‖leftFlow Y 1 - leftFlow A 1‖ ≤ exp (-q*h) := by
  let c := exp (2*(D*h))*exp (-C*h)
  have hm : 0 ≤ D*h := by positivity
  have hl : 0 ≤ c := by unfold c; positivity
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hC := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) h)
  have hl' : c ≤ 1 := by
    unfold c
    rw [← exp_add,exp_le_one_iff]
    linarith [mul_nonneg hq (Nat.cast_nonneg (α:=ℝ) h)]
  have hr (t) (ht : t ∈ uIcc (0:ℝ) 1) : ‖relativeGen A Y t‖ ≤ c :=
    (similarity_price (condition ha (u := t) (by simpa using ht) hm hn)).trans
      (mul_le_mul_of_nonneg_left (he t (by simpa using ht)) (exp_pos _).le)
  apply (flow_residual ha hy hl hr).1.trans
  have hb := (flow_norm (H := A) (t := 1) hm (fun s _ => hn s)).1
  rw [abs_one,mul_one] at hb ⊢
  apply (mul_le_mul hb (exp_small hl hl') (sub_nonneg.mpr (one_le_exp hl)) (exp_pos _).le).trans
  unfold c
  rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith

theorem filter_close (hs : Sheet d₀ r J z F) (hf : Thin g F C) (hh : 0 < h) (hq : 0 ≤ q)
    (hc : q+3*flowRate r J z+1 ≤ C) (i : Torus n) :
    ‖restore (rimBase g F i) (rimTerm g F i) - perPatch g F i‖ ≤ exp (-q*h) :=
  filter_compare (per_cont g F i) (filter_cont (rim_base_herm ..) (rim_herm ..)) hh hq
    (X.rate_nn ..) hc (per_norm hs hh g i) (fun _ ht => per_diff hf i ht)

end TwoD.D
