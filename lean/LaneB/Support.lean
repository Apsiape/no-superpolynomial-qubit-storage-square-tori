import LaneB.Intersection
import LaneB.Conjugate
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

def Expansion (p : S → ℕ) (s : ℕ) (q K : ℝ) (X : Alg d) : Prop :=
  ∃ (N : ℕ) (Y : ℕ → Alg d), (∑ n ∈ Finset.range (N+1), Y n) = X ∧
    (∀ n, Supported d (zone p (s+n)) (Y n)) ∧
    ∑ n ∈ Finset.range (N+1), Real.exp (q*n) * ‖Y n‖ ≤ K

theorem expansion_path {p r : S → ℕ} {C D a b q : ℝ} {f : ℝ → Alg d}
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hq : 1 ≤ q) (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (cuts : Finset ℝ)
    (h : ∀ t ∈ Set.Ioo a b, t ∉ cuts → ∃ H : Alg d,
      HasDerivAt f (bracket H (f t)) t ∧ Projected p H C D (q+8*C*(b-a)) ∧
        Projected r H C D (q+8*C*(b-a)))
    {s : ℕ} (hi : Supported d (zone (paired p r) s) (f a)) :
    Expansion (paired p r) s q (2 * ‖f a‖ * Real.exp (layerCost s C D*(b-a))) (f b) := by
  let u := beyond (paired p r) s
  let N := Finset.univ.sup u
  have hp (x) : u x ≤ N := Finset.le_sup (f := u) (Finset.mem_univ x)
  exact ⟨N,fun n => layer d u n (f b),layer_exact hp _,fun n => by
    rw [← beyond_zone]
    exact layer_support _ _ _,support_path hc hd hq hab hf cuts h hi N hp⟩

theorem support_left {p r : S → ℕ} {C D T q : ℝ} {H : ℝ → Alg d}
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hq : 1 ≤ q) (ht : 0 ≤ T)
    (hh : Continuous H)
    (h : ∀ t ∈ Set.Ioo 0 T, Projected p (H t) C D (q+8*C*T) ∧
      Projected r (H t) C D (q+8*C*T))
    {s : ℕ} {X : Alg d} (hi : Supported d (zone (paired p r) s) X) :
    Expansion (paired p r) s q (2 * ‖X‖ * Real.exp (layerCost s C D*T))
      (leftFlow H T * X * (leftFlow H T)⁻¹) := by
  have hi' : Supported d (zone (paired p r) s) (transported H X 0) := by
    rwa [transported_zero]
  have h0 := expansion_path hc hd hq ht (transported_cont hh X).continuousOn ∅
    (fun t h' _ => ⟨H t,transported_deriv hh X t,by rw [sub_zero]; exact h t h'⟩) hi'
  rw [transported_zero,sub_zero] at h0
  exact h0

theorem support_right {p r : S → ℕ} {C D T q : ℝ} {H : ℝ → Alg d}
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hq : 1 ≤ q) (ht : 0 ≤ T)
    (hh : Continuous H)
    (h : ∀ t ∈ Set.Ioo 0 T, Projected p (H t) C D (q+8*C*T) ∧
      Projected r (H t) C D (q+8*C*T))
    {s : ℕ} {X : Alg d} (hi : Supported d (zone (paired p r) s) X) :
    Expansion (paired p r) s q (2 * ‖X‖ * Real.exp (layerCost s C D*T))
      (rightFlow H T * X * (rightFlow H T)⁻¹) := by
  rw [reflect_flow hh]
  refine support_left hc hd hq ht (hh.comp (continuous_const.sub continuous_id)) ?_ hi
  intro t h'
  exact h (T-t) ⟨sub_pos.mpr h'.2,sub_lt_self _ h'.1⟩

end TwoD.B
