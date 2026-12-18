import LaneB.CoastRates
import LaneB.PerRoot
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
set_option linter.unusedSectionVars false
open TwoD.J
variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

variable {L h k n m d₀ z : ℕ} {e : Sites (Torus L)} {s : Finset (Torus L)}
  {r J β : ℝ} {F : Interaction e}
theorem reflected_supported {H : ℝ → Alg d} (hh : Continuous H) {u : Finset S}
    (hs : ∀ t, Supported d u (H t)) (t : ℝ) : Supported d u (rightFlow H t) := by
  rw [reflect_flow hh]
  exact left_supported (hh.comp (continuous_const.sub continuous_id)) (fun s => hs _) t

theorem right_split {H J : ℝ → Alg d} (hh : Continuous H) (hj : Continuous J)
    {u v : Finset S} (hs : ∀ t, Supported d u (H t)) (ht : ∀ t, Supported d v (J t))
    (hd : Disjoint u v) (t : ℝ) :
    rightFlow (H+J) t = rightFlow H t * rightFlow J t := by
  rw [reflect_flow (hh.add hj),reflect_flow hh,reflect_flow hj]
  symm
  refine left_from_deriv (f := fun s => leftFlow (fun a => H (t-a)) s *
    leftFlow (fun a => J (t-a)) s) ((hh.add hj).comp (continuous_const.sub continuous_id))
    (by simp [left_zero]) ?_ t
  intro s
  have hj' : Continuous (fun a => J (t-a)) := hj.comp (continuous_const.sub continuous_id)
  have hm := (supported_prod _ _ _ _ (left_supported (H := fun a => H (t-a))
    (hh.comp (continuous_const.sub continuous_id)) (fun a => hs _) s) (ht (t-s))).2 hd
  convert! ((left_deriv (H := fun a => H (t-a)) (hh.comp (continuous_const.sub continuous_id)) s).mul
    (left_deriv hj' s)) using 1
  simp only [Function.comp_apply,Pi.sub_apply,id_eq,Pi.add_apply,add_mul,mul_assoc]
  rw [← mul_assoc (leftFlow _ _) (J _),hm.eq,mul_assoc]

theorem reflected_error {H J : ℝ → Op ι} (hh : Continuous H) (hj : Continuous J)
    {l E x : ℝ} (hl : 0 ≤ l) (he : 0 ≤ E) (hx : x ≤ 1)
    (h₁ : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖H t‖ ≤ l)
    (h₂ : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖J t-H t‖ ≤ E)
    (h₃ : Real.exp l * (Real.exp l * E) ≤ x) :
    ‖rel (rightFlow H 1) (rightFlow J 1) - 1‖ ≤ Real.exp 1*x := by
  let A := fun t => H (1-t)
  let B := fun t => J (1-t)
  have ha : Continuous A := hh.comp (continuous_const.sub continuous_id)
  have hb : Continuous B := hj.comp (continuous_const.sub continuous_id)
  have hn := (by positivity : 0 ≤ Real.exp l * (Real.exp l * E)).trans h₃
  rw [reflect_flow hh,reflect_flow hj,relative_flow ha hb]
  have ht (t) (ht : t ∈ Set.uIcc (0:ℝ) 1) : ‖relativeGen A B t‖ ≤ x := by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hr := ht.1
    have hu := ht.2
    have hc (s) (hs : s ∈ Set.uIcc 0 t) : ‖A s‖ ≤ l := by
      rw [Set.uIcc_of_le hr] at hs
      exact h₁ _ ⟨by linarith [hs.2],by linarith [hs.1]⟩
    have hg : Real.exp (l*|t|) ≤ Real.exp l :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_right hl (by rwa [abs_of_nonneg hr]))
    have hd := mul_le_mul ((inverse_norm ha hl hc).1.trans hg) ((flow_norm hl hc).1.trans hg)
      (norm_nonneg _) (Real.exp_pos _).le
    apply (similarity_price hd).trans
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (h₂ (1-t) ⟨by linarith,by linarith⟩) (Real.exp_pos _).le) (Real.exp_pos _).le).trans h₃
  apply (flow_minus_one hn ht).trans
  rw [abs_one,mul_one]
  exact exp_small hn hx

end TwoD.B

