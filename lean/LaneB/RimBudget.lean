import LaneB.CoastRates
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
set_option linter.unusedSectionVars false
open TwoD.J
variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

variable {L h k n m d₀ z : ℕ} {e : Sites (Torus L)} {s : Finset (Torus L)}
  {r J β : ℝ} {F : Interaction e}
variable (b : CoastParams)

def CoastParams.column (c : ℝ) (k : ℕ) := gramTol c (b.err k * b.time k) 1 (b.time k)
def CoastParams.bandCost (c : ℝ) (k : ℕ) :=
  bandTol c (b.err k * b.time k) (Real.exp (2*b.long)) (2*b.long) 1 (b.time k)
def CoastParams.gramFee (c : ℝ) (k : ℕ) := (2+b.column c k)*b.column c k
def CoastParams.price (c : ℝ) (k : ℕ) :=
  2*b.gramFee c k + (2*annulusDrift (3*b.bandCost c k) (6*b.err k) + 8*b.err k)

structure RimBudget (b : CoastParams) (c : ℝ) (k : ℕ) : Prop where
  range : ⌈b.range⌉₊ ≤ k
  small : b.load k ≤ 1
  echo : b.load k*b.time k ≤ 1
  near : b.err k ≤ 1/6
  pos : 0 < c
  disk : 2*diskCost*c ≤ 1
  time : 1 ≤ b.time k
  short : b.err k ≤ c
  long : 2*b.long ≤ c * Real.exp (b.time k)
  band : b.bandCost c k < 1

theorem CoastParams.gram_nn {c : ℝ} (hc : 0 < c) (k : ℕ) : 0 ≤ b.gramFee c k := by
  have he := b.err_nn k
  have ht := b.time_nn k
  have hd := diskError_pos hc
  have hu : 0 ≤ b.column c k := by
    apply smearError_nn _ (by norm_num)
    positivity
  exact mul_nonneg (by positivity) hu

theorem CoastParams.band_nn {c : ℝ} (hc : 0 < c) (k : ℕ) : 0 ≤ b.bandCost c k :=
  bandTol_nn hc (mul_nonneg (b.err_nn _) (b.time_nn _)) (Real.exp_pos _).le

theorem drift_small {f g : ℕ → ℝ} (hf : ExpSmall f) (hg : ExpSmall g) :
    ExpSmall (fun k => annulusDrift (f k) (g k)) := by
  have h : ExpSmall (fun k => (1+g k)*(1+f k)*(1+g k)-1) := by
    have he (k : ℕ) : (1+g k)*(1+f k)*(1+g k)-1 =
        f k + 2*g k + g k*g k + 2*(g k*f k) + g k*g k*f k := by ring
    simp_rw [he]
    exact (((hf.add (hg.scale 2)).add (hg.mul hg)).add ((hg.mul hf).scale _)).add
      ((hg.mul hg).mul hf)
  exact h.root

theorem CoastParams.elapse {f : ℕ → ℝ} (hf : ExpSmall f) :
    ExpSmall (fun k => f k*b.time k) := by
  simp_rw [b.time_eq,← mul_assoc]
  exact (hf.times _).times_linear

theorem CoastParams.budgets :
    ∃ (q : ℝ), 0 < q ∧ ∀ᶠ k : ℕ in atTop,
    ∃ c : ℝ, RimBudget b c k ∧ b.price c k ≤ Real.exp (-q*k) := by
  have ht := inv_pos.mpr b.delay_pos
  obtain ⟨c,hc,hp,h₁⟩ := small_window b.err_small ht b.long b.time_eq
  have h₂ := time_small ht b.time_eq
  have h₃ := b.elapse b.err_small
  have hg : ExpSmall (fun k => b.column (c k) k) := column_small hc h₃ h₂
  have hb : ExpSmall (fun k => b.bandCost (c k) k) := register_small hc h₃ h₂ b.long
  have hu : ExpSmall (fun k => b.price (c k) k) :=
    ((hg.add_const_mul 2 hg).scale 2).add (((drift_small (hb.scale 3) (b.err_small.scale 6)).scale 2).add
      (b.err_small.scale 8))
  obtain ⟨q,hq,hq'⟩ := hu.bound
  refine ⟨q,hq,?_⟩
  filter_upwards [eventually_ge_atTop ⌈b.range⌉₊,b.load_small.below one_pos,
    (b.elapse b.load_small).below one_pos,b.err_small.below (by norm_num : (0:ℝ)<1/6),
    h₁,hb.below one_pos,hq'] with k hk hl he hu h ha hv
  exact ⟨c k,⟨hk,hl.le,he.le,hu.le,hp k,h.1,h.2.1,h.2.2.1,h.2.2.2,ha⟩,hv⟩

end TwoD.B

