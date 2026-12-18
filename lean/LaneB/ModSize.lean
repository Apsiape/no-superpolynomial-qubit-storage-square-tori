import LaneB.WidthGrowth
import LaneB.BandEchoes
import LaneB.BandSize
import LaneB.LogSize
import LaneB.TraceCondition
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
set_option linter.unusedSectionVars false
open TwoD.J
variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L h r k n : ℕ} {e : Sites (Torus L)} {a : Axes (Torus L)} {o : Torus L}
  {H : ℝ}

variable {Z : Finset (Torus L)} {v : TwoD.J.Visible} {m : BandModel e Z v}

def boxFactor (H : ℝ) := 141^2*(⌈H⌉₊:ℝ)*H

def modEnvelope (H u : ℝ) :=
  let C := 2*(boxFactor H + H)+u
  C*Real.exp u^3 + C*Real.exp u^2 + C*Real.exp u + 1

theorem mod_estimate {A B Y : Op ι} {u : ℝ} (hH : 1 ≤ H) (hu : 0 ≤ u) (hh : 0 < h)
    (ha : ‖A‖ ≤ boxFactor H * (h:ℝ)^2) (hb : ‖B‖ ≤ boxFactor H * (h:ℝ)^2)
    (hy : ‖Y‖ ≤ ‖B‖ + H*(h:ℝ)^2) :
    modSpeed A B Y u + 1 ≤ modEnvelope H u * (h:ℝ)^2 := by
  let C := 2*(boxFactor H + H)+u
  have hn : 1 ≤ (h:ℝ)^2 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ h from hh))
  have he := le_mul_of_one_le_right hu hn
  have hp := mul_nonneg (zero_le_one.trans hH) (sq_nonneg (h:ℝ))
  have h₁ : 2*‖A‖+u ≤ C*(h:ℝ)^2 := by unfold C; linarith
  have h₂ : 2*‖B‖+u ≤ C*(h:ℝ)^2 := by unfold C; linarith
  have h₃ : 2*‖Y‖+u ≤ C*(h:ℝ)^2 := by unfold C; linarith
  have h₄ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ Real.exp u^3 by positivity)
  have h₅ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ Real.exp u^2 by positivity)
  have h₆ := mul_le_mul_of_nonneg_right h₃ (Real.exp_pos u).le
  unfold modSpeed modEnvelope
  dsimp only
  unfold C at h₄ h₅ h₆
  linarith

theorem box_energy {F : Interaction e} (hF : Sheet ⌈H⌉₊ H H ⌈H⌉₊ F)
    (hH : 1 ≤ H) (hc : cleanTerms F) (hs : ∀ i, F.supp i ⊆ Z)
    (hh : 0 < h) (hz : Z.card ≤ (2*(70*h)+1)^2) :
    ‖energy F‖ ≤ boxFactor H * (h:ℝ)^2 := by
  have hn : (Z.card:ℝ) ≤ (141*(h:ℝ))^2 := by
    exact_mod_cast hz.trans (Nat.pow_le_pow_left (show 2*(70*h)+1 ≤ 141*h by omega) 2)
  apply (clean_energy hF hH hc hs).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn
    (Nat.cast_nonneg ⌈H⌉₊)) (zero_le_one.trans hH)).trans_eq
  unfold boxFactor
  ring

theorem cut_mod (hf : BandForm a o h r k H m) (hs : scaleClean m)
    {u : ℝ} (hH : 1 ≤ H) (hu : 0 ≤ u) (hh : 0 < h) (hz : Z.card ≤ (2*(70*h)+1)^2)
    (ht : modEnvelope H u * (h:ℝ)^2 ≤ 2^(k^3)) :
    let B := energy (onceCut a r k m.interaction)
    modSpeed (energy m.interaction) B (zLog (dressed B (bandY m))) u + 1 ≤ 2^(k^3) := by
  have hK : Sheet ⌈H⌉₊ H H ⌈H⌉₊ (onceCut a r k m.interaction) := prune_sheet hf.localK _
  have ha := box_energy hf.localK hH hs.1 (fun i => (hf.sectors i).1) hh hz
  have hb := box_energy hK hH (prune_clean hs.1 _) (fun i => (hf.sectors i).1) hh hz
  obtain ⟨h1,h2⟩ := trace_condition hf hs
  have hd := dressed_size (energy_hermitian (onceCut a r k m.interaction))
    (band_pd hf).2.2.isUnit (mul_nonneg (zero_le_one.trans hH) (sq_nonneg _)) h1 h2
  exact (mod_estimate hH hu hh ha hb hd).trans ht

end TwoD.B

