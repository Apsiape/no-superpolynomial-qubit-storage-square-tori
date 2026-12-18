import LaneB.Bins
import LaneB.Drift
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

def Projected (p : S → ℕ) (H : Alg d) (C D Q : ℝ) : Prop :=
  ∃ (τ : Type) (_ : Fintype τ) (k w : τ → ℕ) (A : τ → Alg d),
    H = ∑ i, A i ∧ (∀ i, Supported d (window p (k i) (w i)) (A i)) ∧
    BinBound k (fun i => ‖A i‖) C ∧
    BinBound k (fun i => Real.exp ((2*Q+1)*w i) * ‖A i‖) D

def layerCost (s : ℕ) (C D : ℝ) := 8 * (((s:ℝ)+1)*C + 4*D)

theorem projected_control {p : S → ℕ} {H : Alg d} {C D q Q : ℝ}
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hq : 1 ≤ q) (hQ : q ≤ Q) (hh : Projected p H C D Q)
    (s N : ℕ) : Controlled (beyond p s) N q (8*C) (layerCost s C D) (ad H) := by
  obtain ⟨τ,ht,k,w,A,rfl,ha,hb,he⟩ := hh
  intro m X hx
  rw [ad_apply,bracket,Matrix.sum_mul,Matrix.mul_sum,← Finset.sum_sub_distrib]
  apply (layers_triangle _ _ _ _ _).trans
  apply (Finset.sum_le_sum fun i _ => window_layer hq hQ hx (ha i) N).trans
  rw [← Finset.sum_mul,← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (mul_le_mul_of_nonneg_left (charge_sum hc hd hb he (s+m)) (by norm_num : (0:ℝ) ≤ 8)).trans_eq
  rw [Nat.cast_add,layerCost]
  ring

theorem projected_neg {p : S → ℕ} {H : Alg d} {C D Q : ℝ}
    (hh : Projected p H C D Q) : Projected p (-H) C D Q := by
  obtain ⟨τ,ht,k,w,A,rfl,ha,hb,he⟩ := hh
  refine ⟨τ,ht,k,w,fun i => -A i,by rw [Finset.sum_neg_distrib],?_,?_,?_⟩
  · intro i
    simpa using supported_scale (ha i) (-1)
  · simpa only [norm_neg] using hb
  · simpa only [norm_neg] using he

theorem projected_adj {p : S → ℕ} {H : Alg d} {C D Q : ℝ}
    (hh : Projected p H C D Q) : Projected p Hᴴ C D Q := by
  obtain ⟨τ,ht,k,w,A,rfl,ha,hb,he⟩ := hh
  refine ⟨τ,ht,k,w,fun i => (A i)ᴴ,by rw [conjTranspose_sum],?_,?_,?_⟩
  · intro i
    obtain ⟨B,hB⟩ := ha i
    exact ⟨Bᴴ,by dsimp only; rw [← embed_adj,hB]⟩
  · simpa only [← Matrix.star_eq_conjTranspose,norm_star] using hb
  · simpa only [← Matrix.star_eq_conjTranspose,norm_star] using he

theorem projected_path {p : S → ℕ} {C D a b q : ℝ} {f : ℝ → Alg d}
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hq : 1 ≤ q) (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (cuts : Finset ℝ)
    (h : ∀ t ∈ Set.Ioo a b, t ∉ cuts → ∃ H : Alg d,
      HasDerivAt f (bracket H (f t)) t ∧ Projected p H C D (q+8*C*(b-a)))
    (s N : ℕ) (hp : ∀ x, beyond p s x ≤ N) :
    layerWeight (beyond p s) N q (f b) ≤
      layerWeight (beyond p s) N (q+8*C*(b-a)) (f a) * Real.exp (layerCost s C D*(b-a)) := by
  apply layer_path hp hab (by positivity) hf cuts
  intro t ht hg
  obtain ⟨H,hH,hP⟩ := h t ht hg
  exact ⟨ad H,hH,fun _ hr => projected_control hc hd (hq.trans hr.1) hr.2 hP s N⟩

end TwoD.B
