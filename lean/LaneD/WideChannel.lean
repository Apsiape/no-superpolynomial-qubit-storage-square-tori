import LaneD.OnSites
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

variable {τ : Type} [Fintype τ] [DecidableEq τ]

def wideK (τ : Type) [Fintype τ] [DecidableEq τ] (E : Channel ι κ) (j : Fin E.count) :=
  E.K j ⊗ₖ (1 : Op τ)

theorem wide_push (E : Channel ι κ) (X : Op (ι × τ)) :
    amplify E.act X = pushState (wideK τ E) X := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp [amplify,Channel.act,pushState,wideK,Matrix.sum_apply,Matrix.mul_apply,block,
    Fintype.sum_prod_type,Matrix.one_apply,apply_ite (starRingEnd ℂ)]

theorem wide_pull (E : Channel ι κ) (X : Op (κ × τ)) :
    amplify (adjAct E) X = pull (wideK τ E) X := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp [amplify,adjAct,pull,wideK,Matrix.sum_apply,Matrix.mul_apply,block,
    Fintype.sum_prod_type,Matrix.one_apply,apply_ite (starRingEnd ℂ)]

theorem wide_hc (E : Channel ι κ) {X : Op (κ × τ)} (hx : HC X) :
    HC (amplify (adjAct E) X) := by
  rw [wide_pull]
  apply pull_HC _ _ hx
  rw [pull_one]
  simp only [wideK,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,one_mul,
    ← kron_sum_left,E.tp,one_kronecker_one,le_refl]

theorem wide_state (E : Channel ι κ) {X : Op (ι × τ)} (hx : IsState X) :
    IsState (amplify E.act X) := by
  refine ⟨?_,(amplify_trace (channel_tp E) X).trans hx.2⟩
  rw [wide_push]
  exact Matrix.nonneg_iff_posSemidef.mp (push_pos _ hx.1.nonneg)

theorem wide_contract (E : Channel ι κ) {X Y : Op (ι × τ)} {δ : ℝ} (h : Within δ X Y) :
    Within δ (amplify E.act X) (amplify E.act Y) := by
  intro T ht
  have he := h _ (wide_hc E ht)
  simp only [mass,sub_mul,trace_sub,amplify_dual (channel_dual E)] at he ⊢
  exact he

end TwoD.D
