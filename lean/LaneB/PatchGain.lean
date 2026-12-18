import LaneB.PatchProduct
import LaneB.JointGain
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {τ : Type} [DecidableEq τ]

theorem marked_interpolate {E : τ → Finset S} {J : Finset τ} {X Y : Alg d}
    {ε M q : ℝ} (hq : 0 ≤ q) (he : ‖X-Y‖ ≤ ε) (hm : ε ≤ M)
    (hy : ∀ i ∈ J, Supported d (E i)ᶜ Y)
    (hx : ∀ I ⊆ J, ‖marked d E I X‖ ≤ q^I.card * M)
    (I : Finset τ) (hi : I ⊆ J) :
    ‖marked d E I (X-Y)‖ ≤ Real.sqrt (ε*M) * Real.sqrt (2*q)^I.card := by
  have hε := (norm_nonneg _).trans he
  have hM := hε.trans hm
  have h1 := (marked_norm E I (X-Y)).trans (mul_le_mul_of_nonneg_left he (by positivity))
  have h2 : ‖marked d E I (X-Y)‖ ≤ q^I.card*M := by
    rcases I.eq_empty_or_nonempty with g|⟨i,h⟩
    · rw [g,marked_empty,Finset.card_empty,pow_zero,one_mul]; exact he.trans hm
    rw [map_sub,marked_zero _ h (hy i (hi h)),sub_zero]
    exact hx I hi
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),← pow_mul,mul_comm I.card,pow_mul,
    Real.sq_sqrt (by positivity),mul_pow,pow_two]
  exact (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem simultaneous_patches {E : τ → Finset S} {D : τ → Alg d} {B ε M q : ℝ}
    (hb : 0 ≤ B) (hq : 0 ≤ q)
    (l : List τ) (hl : l.Nodup) (hd : ∀ i ∈ l, IsUnit (D i))
    (hs : ∀ i ∈ l, Supported d (E i) (D i))
    (hp : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → Disjoint (E i) (E j))
    (hc : ∀ i ∈ l, ‖(D i)⁻¹‖*‖D i‖ ≤ B)
    {X Y : Alg d} (he : ‖X-Y‖ ≤ ε) (hm : ε ≤ M)
    (hy : ∀ i ∈ l.toFinset, Supported d (E i)ᶜ Y)
    (hx : ∀ I ⊆ l.toFinset, ‖marked d E I X‖ ≤ q^I.card * M)
    (hsmall : B*Real.sqrt (2*q)*l.length ≤ 1) :
    ‖similarity (l.map D).prod (X-Y)‖ ≤ Real.sqrt (ε*M) * Real.exp 1 := by
  apply (patch_product hb (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) l hl hd hs hp hc _
    (marked_interpolate hq he hm hy hx)).trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply le_trans (b := Real.exp (B*Real.sqrt (2*q)) ^ l.length)
  · exact pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) _
  rw [← Real.exp_nat_mul,Real.exp_le_exp,mul_comm]
  exact hsmall


end TwoD.B
