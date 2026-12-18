import LaneA.Wing
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.A
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 160000


def width (b : Bounds) : ℝ := (b.d₀:ℝ)^2 + 1

theorem width_pos (b : Bounds) : 0 < width b := by unfold width; positivity

theorem label_count {b : Bounds} {β : ℝ} {h : Interaction d} (hh : Bounded b β h) (x : S) :
    (Fintype.card (Labels d x) : ℝ) ≤ width b := by
  simp only [Labels,Fintype.card_fin,Nat.cast_pow,width]
  have := (hh.1 x).1
  exact (show (d.dim x:ℝ)^2 ≤ (b.d₀:ℝ)^2 by gcongr).trans (le_add_of_nonneg_right one_pos.le)

theorem site_decomp (x : S) (A : Op (Local d x)) :
    ∃ f : Local d x → Config d, site d x A =
      ∑ i, ∑ j, A i j • mask {x} (f i) (f j) := by
  let f (i : Local d x) := Function.update (fun y => (⟨0,d.pos y⟩ : Local d y)) x i
  refine ⟨f,?_⟩
  have he (i : Local d x) : f i x = i := Function.update_self ..
  simp only [mask_single,he]
  change siteMap d x A = ∑ i, ∑ j, A i j • siteMap d x (single i j 1)
  simp only [← map_smul,← map_sum]
  congr 1
  ext i j
  simp [Matrix.sum_apply,single_apply,ite_and]

theorem letter_local (F : Tests d) (x : S) (a : Labels d x) :
    Localizes {x} (letter F x a) := by
  obtain ⟨f,hf⟩ := site_decomp x (F.F x a)
  rw [letter,hf]
  intro s hs p q
  apply Commute.sum_left
  intro i _
  apply Commute.sum_left
  exact fun j _ => (mask_local _ _ _ _ hs p q).smul_left _

theorem letter_norm {b : Bounds} {β : ℝ} {h : Interaction d} (hh : Bounded b β h)
    (F : Tests d) (x : S) (a : Labels d x) : ‖letter F x a‖ ≤ width b := by
  obtain ⟨f,hf⟩ := site_decomp x (F.F x a)
  rw [letter,hf]
  calc
    _ ≤ ∑ _ : Local d x, ∑ _ : Local d x, (1:ℝ) := by
      apply (norm_sum_le _ _).trans
      refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (mask_bound ..)).trans (test_entry ..)
    _ ≤ _ := by simpa [Local,Labels,pow_two] using label_count hh x

theorem turn_norm [Nonempty ι] {H : Op ι} (hh : H.IsHermitian) (A : Op ι) (t : ℝ) :
    ‖turn H t A‖ = ‖A‖ := by rw [turn_eq hh,mul_comm,move_op hh]

theorem kick_turn {H : Op ι} (hh : H.IsHermitian) (A : Op ι) (t β : ℝ) (z : ℂ) :
    move (β • H) z (turn H t A) = turn H t (move (β • H) z A) := by
  rw [turn_eq hh,turn_eq hh,move_scaled,move_scaled,move_swap]

theorem turn_wing {b : Bounds} {β : ℝ} {h : Interaction d} (hh : Bounded b β h)
    {s : Finset S} (hs : s.card ≤ b.m₀) {A : Alg d} (ha : Localizes s A)
    {r : ℝ} (hr : ‖A‖ ≤ r) {v : ℝ} (hv : |v| ≤ s₀ b) (t : ℝ) :
    Wing (β • energy h) v (turn (energy h) t A) (2*r) := by
  let _ := config_ne d
  have hk := energy_hermitian h
  constructor
  · rw [turn_norm hk]; linarith [norm_nonneg A]
  · rw [kick_turn hk,turn_norm hk,move_real]
    exact (short_kick hh hs ha hv).trans (by linarith)

theorem letter_wing {b : Bounds} {β : ℝ} {h : Interaction d} (hh : Bounded b β h)
    (F : Tests d) (x : S) (a : Labels d x) {v : ℝ} (hv : |v| ≤ s₀ b) (t : ℝ) :
    Wing (β • energy h) v (turn (energy h) t (letter F x a)) (2*width b) :=
  turn_wing hh (by rw [Finset.card_singleton];exact b.hm) (letter_local F x a) (letter_norm hh F x a) hv t

end TwoD.A

