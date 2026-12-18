import LaneJ.Assembly
import LaneJ.LocalBlock

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {L n h d₀ z : ℕ} {g : Mesh L n h} {hn : 100 ∣ n} {d : Sites (Torus L)}
    {β C c D R δ N θ κ₀ : ℝ} {J r : ℝ} {f : Frame d n} {W X Y : Alg d} {t : PerRates}
set_option maxHeartbeats 1200000

open Real

def tiny (K c : ℝ) (h : ℕ) := K * exp (-c*(h:ℝ))

theorem tiny_limit (K : ℝ) (hc : 0 < c) : Tendsto (tiny K c) atTop (𝓝 0) := by
  have hh := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc
  have ht := (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hh)).const_mul K
  unfold tiny
  simpa only [Function.comp_def,neg_mul,mul_zero] using ht

theorem recK_nn (m : ℕ) : 0 ≤ recordK m := by
  have hp := price_ge m
  have ht : 0 < price m := by linarith
  unfold recordK
  positivity

structure Affordable (m : ℕ) (ε η : ℝ) : Prop where
  ep : 0 ≤ ε
  small : price m * ε ≤ 1
  fine : price m * η ≤ 1
  sector : recordK m * ε < 1/8

theorem eventually_afford (m : ℕ) {K : ℝ} (hk : 0 ≤ K) (hc : 0 < c)
    {η : ℕ → ℝ} (ht : Tendsto η atTop (𝓝 0)) :
    ∀ᶠ h in atTop, Affordable m (tiny K c h) (η h) := by
  have hh := tiny_limit K hc
  have hl (a : ℝ) {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
      Tendsto (fun h => a*f h) atTop (𝓝 0) := by simpa using hf.const_mul a
  filter_upwards [(hl (price m) hh).eventually (gt_mem_nhds zero_lt_one),
    (hl (price m) ht).eventually (gt_mem_nhds zero_lt_one),
    (hl (recordK m) hh).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/8))] with h he hn hs
  exact ⟨mul_nonneg hk (exp_pos _).le, he.le, hn.le, hs⟩

theorem assemble_records {ε η : ℝ} (hε : Affordable 10000 ε η) (hη : 0 ≤ η)
    (hp : Oriented g f ε η) (hr : Records g f hn) (hf : Flags g f hn) (ht : Replace g f hn) :
    let δ := 4*(recordK 10000 * ε)
    0 ≤ δ ∧ δ ≤ 1 ∧ Displays g hn δ f.ω := by
  have hs := mul_nonneg (recK_nn 10000) hε.ep
  have hd := hr ε η hε.ep hη hε.small hε.fine hp
  have hz := hf _ hs hε.sector
  have h0 : 0 ≤ 4*(recordK 10000*ε) := mul_nonneg (by norm_num) hs
  have h1 : 4*(recordK 10000*ε) ≤ 1 := by
    have hh := hε.sector
    generalize recordK 10000*ε = z at hh ⊢
    linarith
  exact ⟨h0,h1,ht _ h0 h1 fun a => hz a (hd a)⟩

theorem delta_price {K : ℝ} (hk : 4*recordK 10000*K ≤ C) :
    4*(recordK 10000*tiny K c h) ≤ C*exp (-c*(h:ℝ)) := by
  rw [tiny,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hk (exp_pos _).le

theorem div100 (g : Mesh L n h) : 100 ∣ n := dvd_trans (by decide : 100 ∣ 200) g.even

end TwoD.J
