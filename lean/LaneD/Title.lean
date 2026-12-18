import LaneD.Iterate
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

theorem has_extensions : HasExtensions := by
  intro d₀ r J z β hβ
  obtain ⟨p,hp,h⟩ := uniform_branches d₀ r J z hβ
  refine ⟨p,hp,fun conv c hc => ?_⟩
  obtain ⟨C,N₀,hC,hN,hb⟩ := h conv c hc
  refine ⟨C,N₀,hC,hN,?_⟩
  intro L hL T hT e F hs M P μ ha E R N
  have hk : 0 < L^2 := hN.trans hL
  have hn : 0 < N := by unfold N; exact_mod_cast hk
  have ht := (Real.rpow_pos_of_pos hn p).trans_le hT
  have hev : Physical P :=
    ⟨fun h₁ h₂ => channel ha.evolves ha.markov h₁ h₂,fun h₁ h₂ h₃ => compose ha.evolves h₁ h₂ h₃⟩
  exact branch_extension hev ht.le hk (mul_nonneg hC.le (Real.rpow_nonneg hn.le _))
    (hb L hL T hT e F hs M P μ ha) E R

theorem theoremD : TwoD.TheoremD_statement := score_of_extensions has_extensions

end TwoD.D
