import LaneD.Bell
import StatementsD
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator Classical ComplexOrder MatrixOrder
namespace TwoD.D

/-- A single density with a common reference and k outputs.
The overlap error is charged once per available output. -/
def Extension (k : ℕ) (F ε : ℝ) : Prop :=
  ∃ ρ : Op (Outputs k), ρ.PosSemidef ∧ trace ρ = 1 ∧
    ∀ j, F - k*ε ≤ (trace (bellEffect j * ρ)).re

theorem extension_bound {k : ℕ} (hk : 0 < k) {F ε : ℝ} (he : Extension k F ε) :
    F ≤ 1 / 2 + 1 / (2 * k) + k*ε := by
  obtain ⟨ρ,hp,ht,hs⟩ := he
  have h := (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hs j)).trans (many_bell hp ht)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have hpos : 0 < (k : ℝ) := by exact_mod_cast hk
  apply (mul_le_mul_iff_right₀ hpos).mp
  rw [mul_add, mul_add, show (k : ℝ) * (1 / (2 * k)) = 1 / 2 by field_simp]
  linarith

/-- The uniform many-output construction needed from the splitting argument. -/
def HasExtensions : Prop :=
  ∀ (d₀ : ℕ) (r J : ℝ) (z : ℕ) (β : ℝ), 0 < β →
    ∃ b : ℝ, 0 < b ∧ ∀ (conv : Convention) (c : ℝ), 0 < c →
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ 1 ≤ N₀ ∧ ∀ L : ℕ, N₀ ≤ L^2 →
      ∀ T : ℝ, ((L^2 : ℕ) : ℝ) ^ b ≤ T →
      ∀ (e : Sites (Torus L)) (h : Interaction e), Sheet d₀ r J z h →
      ∀ M P μ, Averaged conv c β (energy h) M P μ →
      ∀ (E : Channel Bit (Config e)) (R : Channel (Config e) Bit),
        let N : ℝ := (L^2 : ℕ)
        Extension (L^2) (score E (P T 0) R) (C * N^(-9 : ℝ))

theorem score_of_extensions (h : HasExtensions) : TheoremD_statement := by
  intro d₀ r J z β hb
  obtain ⟨b,hp,hs⟩ := h d₀ r J z β hb
  refine ⟨b,hp,fun conv c hc => ?_⟩
  obtain ⟨C,N₀,hC,hsz,he⟩ := hs conv c hc
  refine ⟨C,N₀,hC,hsz,?_⟩
  intro L hL T hT e H hh M P μ ha E R N
  have hk : 0 < L^2 := hsz.trans hL
  have hn : 0 < N := by unfold N; exact_mod_cast hk
  have hz : N * (C * N^(-9 : ℝ)) = C * N^(-8 : ℝ) := by
    rw [mul_left_comm, mul_comm N (N^(-9 : ℝ)), ← Real.rpow_add_one hn.ne',show (-9 : ℝ)+1 = -8 by norm_num]
  rw [← hz]
  exact extension_bound hk (he L hL T hT e H hh M P μ ha E R)

end TwoD.D
