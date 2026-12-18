import LaneB.BoundaryPath
import LaneB.Decoupled
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {τ : Type} [DecidableEq τ]

theorem gain_for_cuts {E V : τ → Finset S} {J : Finset τ} {X K H : Alg d}
    (hk : K.IsHermitian) (hh : H.IsHermitian)
    (he : ∀ i ∈ J, E i ⊆ V i)
    (hc : ∀ i ∈ J, decoupled (V i) K)
    (hx : ∀ i ∈ J, Supported d (V i)ᶜ X)
    {A : τ → Alg d} (hs : H-K = ∑ i ∈ J,A i)
    (ha : ∀ i ∈ J, ∀ j ∈ J, j ≠ i → Supported d (V j)ᶜ (A i))
    {T b : ℝ} (ht : 0 ≤ T) (hb : 0 ≤ b)
    (hp : ∀ t ∈ Set.Icc 0 T, ∀ i ∈ J, ‖evolve K (A i) t - averageOut (E i) (evolve K (A i) t)‖ ≤ b)
    (I : Finset τ) (hi : I ⊆ J) :
    ‖marked d E I (evolve H X T)‖ ≤ jointCost J.card T b ^ I.card * ‖X‖ := by
  let f := hybrid H K X T
  let B (t : ℝ) (i : τ) := evolve K (A i) (T-t)
  have g (t : ℝ) : evolve K (H-K) (T-t) = ∑ i ∈ J,B t i := by
    simp only [hs,B,evolve,Matrix.mul_sum,Matrix.sum_mul]
  have hdf (t : ℝ) : HasDerivAt f (Complex.I • bracket (∑ i ∈ J,B t i) (f t)) t := by
    rw [← g]
    exact hybrid_deriv _ _ _ _ _
  have h0 : f 0 = evolve K X T := by simp only [f,hybrid,evolve_zero,sub_zero]
  have hT : f T = evolve H X T := by simp only [f,hybrid,sub_self,evolve_zero]
  have inc (i : τ) (h : i ∈ J) : (V i)ᶜ ⊆ (E i)ᶜ :=
    fun _ hv => Finset.mem_compl.mpr fun he' => Finset.mem_compl.mp hv (he i h he')
  rw [← hT]
  refine marked_gain (E := E) (A := B) ht hb
    (continuous_iff_continuousAt.mpr fun u => (hdf u).continuousAt)
    (fun u _ => ?_) (fun i h => ?_) (fun u _ => hdf u) (fun u _ => ?_)
    (fun u _ i h j hj hji => ?_) (fun u hu i h => ?_) I hi T (Set.right_mem_Icc.mpr ht)
  · exact le_of_eq ((evolve_norm hk _ _).trans (evolve_norm hh _ _))
  · rw [h0]
    exact supported_mono (inc i h) (decoupled_miss (hc i h) (hx i h) T)
  · rw [← g]
    exact evolve_herm hk (hh.sub hk) _
  · exact supported_mono (inc j hj) (decoupled_miss (hc j hj) (ha i h j hj hji) _)
  · exact hp _ ⟨sub_nonneg.mpr hu.2,sub_le_self _ hu.1⟩ _ h

theorem avg_from_trunc {s : Finset S} {Y : Alg d} (hy : Supported d sᶜ Y) (X : Alg d) :
    ‖X - averageOut s X‖ ≤ 2*‖X-Y‖ := by
  have he := avg_norm s (X-Y)
  rw [avg_sub,avg_fixed hy] at he
  exact (norm_sub_le_norm_sub_add_norm_sub _ Y _).trans (by rw [norm_sub_rev Y]; linarith)

theorem boundary_locality {L d₀ z : ℕ} {r J q : ℝ} {e : Sites (Torus L)}
    {h : Interaction e} (hh : Sheet d₀ r J z h) (hq : 0 ≤ q)
    {s E : Finset (Torus L)} {X : Alg e} (hx : Supported e s X) {j : ℕ}
    (he : Disjoint (ballOn s j) E) (t : ℝ) :
    ‖evolve (energy h) X t - averageOut E (evolve (energy h) X t)‖ ≤
      2 * (2*(d₀:ℝ)^2 * s.card * ‖X‖ * Real.exp (speed (boxBounds 2 d₀ r J z 1) q r*|t|-q*j)) := by
  rw [← turn_evolve (energy_hermitian h)]
  exact (avg_from_trunc (supported_mono
    (fun _ hg => Finset.mem_compl.mpr (Finset.disjoint_left.mp he hg))
    (trunc_supported s j _)) _).trans
    (mul_le_mul_of_nonneg_left (locality_turn hq hh hx j t) (by norm_num))


end TwoD.B
