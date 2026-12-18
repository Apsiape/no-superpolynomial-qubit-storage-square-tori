import LaneB.Expectation
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


theorem right_triangle (W X Y Z : Op ι) :
    rightNorm W (X-Z) ≤ rightNorm W (X-Y) + rightNorm W (Y-Z) := by
  rw [← sub_add_sub_cancel X Y Z,rightNorm,add_mul]
  exact hs_add _ _

theorem additive_pull {τ : Type} [Fintype τ] {V : τ → Matrix ι ι ℂ} (hV : pull V 1 ≤ 1)
    (W : Op ι) {a : ℝ} (ha : 0 ≤ a)
    (hw : ∀ A : Op ι, 0 ≤ A → mass (A * pushState V (W*Wᴴ)) ≤
      mass (A * (W*Wᴴ)) + a^2 * ‖A‖)
    (X : Op ι) : rightNorm W (pull V X) ≤ rightNorm W X + a*‖X‖ := by
  have k := mass_mul_mono (kadison V hV X) (posSemidef_self_mul_conjTranspose W).nonneg
  have h := hw _ (posSemidef_conjTranspose_mul_self X).nonneg
  rw [mass,trace_mul_comm,pull_dual,← trace_mul_comm] at h
  rw [Matrix.l2_opNorm_conjTranspose_mul_self,← pow_two] at h
  have he : hsSq (pull V X * W) ≤ hsSq (X*W) + a^2 * ‖X‖^2 := by
    rw [hsSq_weight,hsSq_weight]
    exact k.trans h
  unfold rightNorm
  apply le_of_sq_le_sq _ (add_nonneg (hs_nn _) (by positivity))
  rw [hs_sq,add_sq,hs_sq,mul_pow]
  exact he.trans (add_le_add (le_add_of_nonneg_right (by have := hs_nn (X*W); positivity)) le_rfl)

def IslandStep (W X : Alg d) (l : List (Finset S)) (s : Finset S) (r c : ℝ) : Prop :=
  ∃ P : Alg d → Alg d, (∀ Y, HC Y → HC (P Y)) ∧
    (∀ Y, Supported d sᶜ (P Y)) ∧
    (∀ Y, ∀ t ∈ l, Supported d tᶜ Y → Supported d tᶜ (P Y)) ∧
    rightNorm W (X-P X) ≤ r ∧
    ∀ Y, HC Y → rightNorm W (P X-P Y) ≤ rightNorm W (X-Y) + c

theorem islands_list (W X : Alg d) (hx : HC X) (l : List (Finset S)) {r c : ℝ}
    (hh : ∀ s ∈ l, IslandStep W X l s r c) :
    ∃ Y, HC Y ∧ (∀ s ∈ l, Supported d sᶜ Y) ∧
      rightNorm W (X-Y) ≤ l.length*(r+c) := by
  induction l with
  | nil => exact ⟨X,hx,by simp,by simp [rightNorm,hs,hsSq]⟩
  | cons s l ih =>
    obtain ⟨P,hp,hm,hk,hr,ht⟩ := hh s (by simp)
    obtain ⟨Y,hy,hs,he⟩ := ih (by
      intro t h
      obtain ⟨Q,h1,h2,h3,h4,h5⟩ := hh t (List.mem_cons_of_mem s h)
      exact ⟨Q,h1,h2,fun Z u hu => h3 Z u (List.mem_cons_of_mem s hu),h4,h5⟩)
    refine ⟨P Y,hp _ hy,?_,?_⟩
    · intro t g
      rcases List.mem_cons.mp g with rfl|g
      · exact hm _
      exact hk Y t (List.mem_cons_of_mem s g) (hs _ g)
    · apply (right_triangle W X (P X) _).trans
      rw [List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith [ht Y hy]


end TwoD.B
