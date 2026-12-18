import LaneB.RowProject
import LaneB.InsertTrial
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


open TwoD.J
variable {τ υ : Type} [Fintype τ] [DecidableEq τ] [Fintype υ] [DecidableEq υ]
    {h r : ℕ} {T : Trial d} {m : TwoD.J.Auxiliary d} {P : Alg d} {v : TwoD.J.Visible}

theorem order_bridge {l u : ℝ} {X Y : Op ι} :
    orderWindow l u X Y ↔ OrderBand l u X Y := by simp only [orderWindow,psd_iff,OrderBand]

theorem positive_band {l u : ℝ} {X Y : Op ι} {F : Op ι →ₗ[ℝ] Op κ}
    (hf : MonotoneMap F) (h : OrderBand l u X Y) : OrderBand l u (F X) (F Y) := by
  apply band_map F _ (fun _ _ => map_smul F _ _) h
  intro A B h
  rw [Matrix.le_iff] at h ⊢
  rw [← map_sub]
  exact hf _ h

theorem marginals
    (A : Alg d →ₗ[ℝ] Op (υ × τ)) (B : Alg d →ₗ[ℝ] Op (υ × κ))
    (D : Op (κ × τ) →ₗ[ℝ] VisibleOp v)
    (ha : MonotoneMap A) (hb : MonotoneMap B) (hd : MonotoneMap D)
    (h₁ : v.actual = D (link (A (fullInput m.A0 m.FA)) (B (bracketB m.FB (before T h r P)))))
    (h₂ : v.split = D (link (A (fullInput m.A0 m.HA)) (B (bracketB m.HB (T.Fr*P))))) :
    TwoD.J.Marginals h r T m P v := by
  intro ε x he he' _ ht
  have hl : 0 ≤ trialLo h r ε x := by unfold trialLo; split; linarith; positivity
  have hu : 0 ≤ trialHi h r ε x := by unfold trialHi; split <;> positivity
  have hf := positive_band ha (order_bridge.mp ht.first)
  have hc := band_amp m.FB (order_bridge.mp ht.clean)
  have hg := positive_band hb (band_chain hl hu hc (band_close.mpr ht.second))
  have hp := ha (fullInput m.A0 m.HA)
    (((posSemidef_self_mul_conjTranspose m.HA).mul_mul_conjTranspose_same m.A0).transpose)
  have hq := hb (bracketB m.FB (before T h r P))
    ((posSemidef_self_mul_conjTranspose _).mul_mul_conjTranspose_same _)
  have hk := positive_band hd (band_link hl hu hp.nonneg hq.nonneg hf hg)
  rw [h₁,h₂,order_bridge,pow_two,pow_two,mul_assoc,mul_assoc (trialHi h r ε x)]
  exact hk


end TwoD.B
