import LaneB.IslandRotation
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}

variable {U : Matrix.unitaryGroup (Config e) ℂ} 

def rotatingTests (U : Matrix.unitaryGroup (Config e) ℂ) (h : ℕ) (δ : ℝ) :=
  ∀ x : Torus L, ∀ a b : Local e x, ∃ T, Supported e (ballOn {x} h) T ∧
    ‖rotate (star U) (unitAt e x a b) - T‖ ≤ δ

theorem local_rotated {X : Alg e} {δ : ℝ} (hu : rotatingTests U h δ) (hx : HC X)
    {x : Torus L} (hs : Supported e (ballOn {x} h)ᶜ X) (a b : Local e x) :
    ‖bracket (unitAt e x a b) (rotate U X)‖ ≤ 2 * δ := by
  obtain ⟨T,ht,he⟩ := hu x a b
  have hg := (supported_prod _ _ _ _ ht hs).2 disjoint_compl_right
  have hh : bracket (rotate (star U) (unitAt e x a b)-T) X =
      bracket (rotate (star U) (unitAt e x a b)) X := by
    rw [bracket,bracket,sub_mul,mul_sub,hg.eq]
    abel
  have hr := bracket_norm (rotate (star U) (unitAt e x a b)-T) X
  rw [hh,← rotate_norm U (bracket _ _),bracket,map_sub,map_mul,map_mul,unrotate_left] at hr
  exact hr.trans ((mul_le_of_le_one_right (by positivity) hx.2).trans
    (mul_le_mul_of_nonneg_left he (by norm_num)))

theorem final_avg {X : Alg e} {δ : ℝ} (hu : rotatingTests U h δ) (hx : HC X)
    {s : Finset (Torus L)} (hs : ∀ x ∈ s, Supported e (ballOn {x} h)ᶜ X)
    {d₀ : ℕ} (hd : ∀ x, e.dim x ≤ d₀) (hδ : 0 ≤ δ) :
    ‖rotate U X - averageOut s (rotate U X)‖ ≤ volume L * (d₀^2 * (2*δ)) := by
  apply (avg_dist s _).trans
  have hi (x) (h : x ∈ s) : influence x (rotate U X) ≤ (d₀:ℝ)^2 * (2*δ) := by
    apply (Finset.sum_le_sum (s := Finset.univ) (fun a _ =>
      Finset.sum_le_sum (s := Finset.univ) (fun b _ => local_rotated hu hx (hs x h) a b))).trans
    simp only [Finset.sum_const,Finset.card_univ,Local,Fintype.card_fin,nsmul_eq_mul,
      ← mul_assoc,pow_two]
    gcongr <;> exact hd x
  apply (Finset.sum_le_sum hi).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  have hh : s.card ≤ L^2 := by simpa [Torus,pow_two] using Finset.card_le_univ s
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh) (by positivity)


end TwoD.B
