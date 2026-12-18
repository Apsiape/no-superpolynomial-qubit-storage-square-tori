import LaneB.BuildWindows
import LaneB.CoastAnnulus
import LaneB.RecoveryInputs
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
set_option linter.unusedSectionVars false
open TwoD.J

theorem correctionRecovery : TwoD.B.CorrectionRecovery_statement := by
  intro H hH
  obtain ⟨q,hq,hh⟩ := eventual_budget H
  refine ⟨1,q,1,zero_le_one,hq,?_⟩
  filter_upwards [hh] with h hbudget
  obtain ⟨c,p⟩ := hbudget
  intro L _ n g e f _ i b r _ hr _
  exact budget_correction hH hr p

example : TwoD.B.CorrectionRecovery_statement := TwoD.B.correctionRecovery

theorem islandRecovery : TwoD.B.IslandRecovery_statement := by
  intro d₀ r J z β _ m
  let b : CoastParams := ⟨d₀,r,|β| * J,z,m⟩
  let B := sweepConst d₀ r J z β
  obtain ⟨q,hq,h⟩ := b.budgets
  refine ⟨coastMin m B,q/11,coastFit m,by positivity,?_⟩
  intro C c hc hp hc'
  obtain ⟨K,hK⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (10*K+100)] with h hh
  let k := h/10
  have hk : K ≤ k := by unfold k; omega
  have hlow : 10*k ≤ h := by unfold k; omega
  have hi : h ≤ 11*k := by unfold k; omega
  have hn : 0 < k := by unfold k; omega
  obtain ⟨a,hu,he⟩ := hK k hk
  intro L hl e F hf
  have hb : b.valid (scaled F β) := beta_sheet hf β
  rw [beta_half]
  exact coast_annuli hb hn hlow hi hu hl hc hp hc' he _

example : TwoD.B.IslandRecovery_statement := TwoD.B.islandRecovery

end TwoD.B

