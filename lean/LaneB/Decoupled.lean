import LaneB.Trim
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


theorem supported_wave {s : Finset S} {H : Alg d} (hh : Supported d s H)
    (t : ℝ) : Supported d s (wave H t) := by
  apply support_iff_miss.mpr
  intro x hx a b
  exact (((support_iff_miss.mp hh x hx a b).smul_left Complex.I).smul_left t).exp_left

theorem wave_sum {A B : Op ι} (h : Commute A B) (t : ℝ) :
    wave (A+B) t = wave A t * wave B t := by
  rw [wave,smul_add,smul_add]
  exact Matrix.exp_add_of_commute _ _
    ((((h.smul_left Complex.I).smul_right Complex.I).smul_left t).smul_right t)

theorem support_pair {s : Finset S} {A B : Alg d} (ha : Supported d s A)
    (hb : Supported d s B) : Supported d s (A*B) := by
  simpa only [Finset.union_idempotent] using (supported_prod _ _ _ _ ha hb).1

def decoupled (s : Finset S) (H : Alg d) :=
  ∃ A B, H = A+B ∧ Supported d sᶜ A ∧ Supported d s B

theorem decoupled_miss {s : Finset S} {H X : Alg d} (h : decoupled s H)
    (hx : Supported d sᶜ X) (t : ℝ) : Supported d sᶜ (evolve H X t) := by
  obtain ⟨A,B,rfl,ha,hb⟩ := h
  have hh := (supported_prod _ _ _ _ ha hb).2 disjoint_compl_left
  have hc := (supported_prod _ _ _ _ (supported_wave hb t) hx).2 disjoint_compl_right
  have he : wave (A+B) (-t) = wave B (-t) * wave A (-t) := by
    rw [add_comm,wave_sum hh.symm]
  rw [evolve,wave_sum hh,he,mul_assoc _ (wave B t) X,hc.eq]
  simp only [mul_assoc,← mul_assoc (wave B t) (wave B (-t)),wave_cancel,one_mul]
  rw [← mul_assoc]
  exact support_pair (support_pair (supported_wave ha t) hx) (supported_wave ha (-t))

theorem evolve_mul (H X Y : Op ι) (t : ℝ) :
    evolve H (X*Y) t = evolve H X t * evolve H Y t := by
  have e : wave H (-t) * wave H t = 1 := by simpa using wave_cancel H (-t)
  simp only [evolve,mul_assoc,← mul_assoc (wave H (-t)) (wave H t),e,one_mul]

theorem evolve_self (H : Op ι) (t : ℝ) : evolve H H t = H := by
  have he : Commute (wave H t) H := (((Commute.refl H).smul_left Complex.I).smul_left t).exp_left
  rw [evolve,he.eq,mul_assoc,wave_cancel,mul_one]

theorem evolve_bracket (H X Y : Op ι) (t : ℝ) :
    evolve H (bracket X Y) t = bracket (evolve H X t) (evolve H Y t) := by
  rw [bracket,bracket,← evolve_mul,← evolve_mul]
  simp only [evolve,mul_sub,sub_mul]

def hybrid (H K X : Op ι) (T t : ℝ) := evolve K (evolve H X t) (T-t)

theorem hybrid_deriv (H K X : Op ι) (T t : ℝ) :
    HasDerivAt (hybrid H K X T)
      (Complex.I • bracket (evolve K (H-K) (T-t)) (hybrid H K X T t)) t := by
  let F := evolve H X
  have h1 := (wave_deriv K (T-t)).scomp t ((hasDerivAt_id' t).const_sub T)
  have h2 := (wave_deriv_neg K (T-t)).scomp t ((hasDerivAt_id' t).const_sub T)
  have e : evolve K (H-K) (T-t) = evolve K H (T-t) - K := by
    conv => rhs; rhs; rw [← evolve_self K (T-t)]
    simp only [evolve,mul_sub,sub_mul]
  have g : bracket (evolve K H (T-t) - K) (hybrid H K X T t) =
      evolve K (bracket H (F t)) (T-t) - bracket K (hybrid H K X T t) := by
    rw [evolve_bracket]
    simp only [hybrid,F,bracket,mul_sub,sub_mul]
    abel
  rw [e,g]
  convert! (h1.mul (evolve_deriv H X t)).mul h2 using 1
  simp only [Function.comp_apply,Pi.mul_apply,Pi.neg_apply,hybrid,F,neg_one_smul,
    neg_neg,bracket,neg_mul,mul_smul_comm,smul_mul_assoc,← smul_sub,← smul_neg,← smul_add,evolve]
  congr 1
  noncomm_ring


end TwoD.B
