import LaneB.Compare
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

theorem unitary_similarity {U : Op ι} (hu : U ∈ unitary (Op ι)) (X : Op ι) :
    ‖similarity U X‖ = ‖X‖ := by
  let W : unitary (Op ι) := ⟨U,hu⟩
  have he : U⁻¹ = star U := Matrix.inv_eq_left_inv hu.1
  rw [similarity_apply,he,CStarRing.norm_mul_coe_unitary _ W]
  exact CStarRing.norm_coe_unitary_mul (star W) X

theorem unitary_bound {U : Op ι} (hu : U ∈ unitary (Op ι)) : ‖U‖ ≤ 1 := by
  let W : unitary (Op ι) := ⟨U,hu⟩
  have he := CStarRing.norm_coe_unitary_mul W 1
  rw [mul_one] at he
  rw [he]
  simpa using product_norm (ι := ι) (m := 0) (fun _ => 1) (by intro i; exact Fin.elim0 i)

theorem unitary_compare {H J : ℝ → Op ι} (hh : Continuous H) (hj : Continuous J)
    {t c : ℝ} (hc : 0 ≤ c) (hu : ∀ s, leftFlow H s ∈ unitary (Op ι))
    (h : ∀ s ∈ Set.uIcc 0 t, ‖J s-H s‖ ≤ c) :
    ‖leftFlow J t - leftFlow H t‖ ≤ Real.exp (c*|t|)-1 ∧
    ‖leftFlow J t‖ ≤ Real.exp (c*|t|) := by
  obtain ⟨ha,hb⟩ := flow_residual hh hj hc (t := t) (fun s hs => by
    rw [relativeGen,unitary_similarity (hu s)]
    exact h s hs)
  exact ⟨ha.trans (mul_le_of_le_one_left (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
      (unitary_bound (hu t))),
    hb.trans (mul_le_of_le_one_left (Real.exp_pos _).le (unitary_bound (hu t)))⟩

theorem echo_comparison {A B D : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian) (hd : IsUnit D)
    {t c : ℝ} (hc : 0 ≤ c)
    (h : ∀ s ∈ Set.uIcc 0 t, ‖similarity D (evolve A (B-A) (-s))-evolve A (B-A) (-s)‖ ≤ c) :
    ‖similarity D (echo A B t) - echo A B t‖ ≤ Real.exp (c*|t|)-1 ∧
    ‖similarity D (echo A B t)‖ ≤ Real.exp (c*|t|) := by
  rw [echo_flow,similar_flow (echo_cont _ _) hd]
  apply unitary_compare (echo_cont A B) ((similarity D).continuous.comp (echo_cont _ _)) hc
  · intro s
    rw [← echo_flow]
    exact echo_unitary ha hb s
  · intro s hs
    rw [Function.comp_apply,echoGen,similarity_apply,mul_smul_comm,smul_mul_assoc,
      ← smul_sub,norm_smul,Complex.norm_I,one_mul]
    exact h s hs

theorem conjugated_compare {H J : ℝ → Op ι} (hh : Continuous H) (hj : Continuous J)
    {D : Op ι} (hd : IsUnit D) {t c R : ℝ} (hc : 0 ≤ c)
    (hb : ∀ s ∈ Set.uIcc 0 t, ‖similarity D (leftFlow H s)‖ ≤ R ∧
      ‖(similarity D (leftFlow H s))⁻¹‖ ≤ R)
    (h : ∀ s ∈ Set.uIcc 0 t, ‖similarity D (J s - H s)‖ ≤ c) :
    ‖similarity D (leftFlow J t)‖ ≤ R * Real.exp (R*c*R*|t|) := by
  have ht := Set.right_mem_uIcc (a := 0) (b := t)
  have hr := (norm_nonneg _).trans (hb t ht).1
  rw [similar_flow hj hd]
  have e (u : ℝ) : leftFlow (similarity D ∘ H) u = similarity D (leftFlow H u) :=
    (similar_flow hh hd u).symm
  have h1 (s : ℝ) (hs : s ∈ Set.uIcc 0 t) :
      ‖relativeGen (similarity D ∘ H) (similarity D ∘ J) s‖ ≤ R*c*R := by
    rw [relativeGen,e,similarity_apply,Function.comp_apply,Function.comp_apply,← map_sub]
    apply (norm_mul_le _ _).trans
    apply mul_le_mul _ (hb s hs).1 (norm_nonneg _) (by positivity)
    exact (norm_mul_le _ _).trans (mul_le_mul (hb s hs).2 (h s hs) (norm_nonneg _) hr)
  apply (flow_residual ((similarity D).continuous.comp hh)
    ((similarity D).continuous.comp hj) (by positivity) h1).2.trans
  rw [e]
  exact mul_le_mul_of_nonneg_right (hb t ht).1 (Real.exp_pos _).le

end TwoD.B
