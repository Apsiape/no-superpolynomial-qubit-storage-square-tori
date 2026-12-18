import LaneB.EchoNear
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

theorem left_commute {H : ℝ → Op ι} (hh : Continuous H)
    {X : Op ι} (hc : ∀ t, Commute (H t) X) (t : ℝ) : Commute (leftFlow H t) X := by
  have he (s : ℝ) : HasDerivAt (fun u => rightFlow (-H) u * X * leftFlow H u) 0 s := by
    convert! ((right_deriv hh.neg s).mul_const X).mul (left_deriv hh s) using 1
    simp only [Pi.neg_apply,mul_neg,neg_mul,mul_assoc]
    rw [← mul_assoc (H s) X,(hc s).eq,mul_assoc X,neg_add_cancel]
  have h1 := at_zero_of_const he t
  rw [right_zero,left_zero,one_mul,mul_one] at h1
  have h2 := congrArg (fun A => leftFlow H t * A) h1
  rw [← mul_assoc,← mul_assoc,mul_eq_one_comm.mp (inverse_flow hh t),one_mul] at h2
  exact h2.symm

theorem left_supported {H : ℝ → Alg d} (hh : Continuous H) {s : Finset S}
    (hs : ∀ t, Supported d s (H t)) (t : ℝ) : Supported d s (leftFlow H t) :=
  support_iff_miss.mpr fun x hx a b => left_commute hh
    (fun u => support_iff_miss.mp (hs u) x hx a b) t

theorem supported_adjoint {s : Finset S} {X : Alg d} (hx : Supported d s X) :
    Supported d s Xᴴ := by
  obtain ⟨B,rfl⟩ := hx
  exact ⟨Bᴴ,embed_adj _ _⟩

theorem adj_wave {H : Op ι} (hh : H.IsHermitian) (t : ℝ) : (wave H t)ᴴ = wave H (-t) := by
  have he : (wave H t)ᴴ * wave H t = 1 := (wave_unitary hh t).1
  calc
    _ = (wave H t)ᴴ * (wave H t * wave H (-t)) := by rw [wave_cancel,mul_one]
    _ = _ := by rw [← mul_assoc,he,one_mul]

theorem evolve_herm {H X : Op ι} (hh : H.IsHermitian) (hx : X.IsHermitian) (t : ℝ) :
    (evolve H X t)ᴴ = evolve H X t := by
  rw [evolve,conjTranspose_mul,conjTranspose_mul,adj_wave hh,adj_wave hh,hx.eq,neg_neg,mul_assoc]

theorem supported_sum {τ : Type} (a : Finset τ) {s : Finset S} {X : τ → Alg d}
    (h : ∀ i ∈ a, Supported d s (X i)) : Supported d s (∑ i ∈ a, X i) := by
  apply support_iff_miss.mpr
  intro x hx i j
  change (∑ l ∈ a, X l) * _ = _ * (∑ l ∈ a, X l)
  rw [Matrix.sum_mul, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun l hl => (support_iff_miss.mp (h l hl) x hx i j).eq

variable {L : ℕ} {e : Sites (Torus L)} {τ : Type} [Fintype τ]

def trimGen (s : τ → Finset (Torus L)) (V : τ → Alg e)
    (j : τ → ℕ) (H : Alg e) (t : ℝ) := Complex.I • trimmed s V j H (-t)

theorem trim_cont (s : τ → Finset (Torus L)) (V : τ → Alg e)
    (j : τ → ℕ) (H : Alg e) : Continuous (trimGen s V j H) := by
  refine Continuous.const_smul (g := fun t => trimmed s V j H (-t)) ?_ Complex.I
  unfold trimmed
  apply continuous_finsetSum
  intro i _
  have hc : Continuous (evolve H (V i)) :=
    continuous_iff_continuousAt.mpr fun t => (evolve_deriv _ _ t).continuousAt
  exact (projectOnto e (ballOn (s i) (j i))).continuous.comp (hc.comp continuous_id.neg)

theorem trim_unitary (s : τ → Finset (Torus L)) {V : τ → Alg e}
    (hv : ∀ i, (V i).IsHermitian) (j : τ → ℕ) {H : Alg e} (hh : H.IsHermitian) (t : ℝ) :
    leftFlow (trimGen s V j H) t ∈ unitary (Alg e) := by
  apply left_unitary (trim_cont _ _ _ _)
  intro u
  simp only [trimGen,trimmed,conjTranspose_smul,Complex.star_def,Complex.conj_I,neg_smul,
    conjTranspose_sum,truncate,avg_adj,evolve_herm hh (hv _)]

theorem trim_support {s : τ → Finset (Torus L)} (V : τ → Alg e)
    {j : τ → ℕ} {u : Finset (Torus L)} (hu : ∀ i, ballOn (s i) (j i) ⊆ u)
    (H : Alg e) (t : ℝ) : Supported e u (leftFlow (trimGen s V j H) t) := by
  apply left_supported (trim_cont _ _ _ _)
  intro v
  have he : Supported e u (trimmed s V j H (-v)) :=
    supported_sum _ fun i _ => supported_mono (hu i) (trunc_supported _ _ _)
  exact support_iff_miss.mpr fun x hx a b => (support_iff_miss.mp he x hx a b).smul_left Complex.I

end TwoD.B
