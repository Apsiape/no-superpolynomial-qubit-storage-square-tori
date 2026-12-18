import LaneJ.Polynomial
import LaneJ.Four

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

theorem trivial_pair {W X Y : Op ι} (hw : hs W = 1) (hx : HC X) (hy : HC Y) :
    rightNorm W (bracket X Y) ≤ 2 := by
  apply (hs_left _ W).trans
  rw [hw,mul_one]
  exact diff_bound (mul_bound hx.2 hy.2) (mul_bound hy.2 hx.2)

def AtSize (d₀ : ℕ) (r J : ℝ) (z : ℕ) (β θ p C a : ℝ) (L : ℕ) : Prop :=
  ∀ (e : Sites (Torus L)) (h : Interaction e), Sheet d₀ r J z h →
    ∀ (F : Tests e) (X Y : Alg e), HC X → HC Y →
    let W := G β (energy h)
    let N : ℝ := (L^2 : ℕ)
    rightNorm W (bracket X Y) ≤ C*N^a*(grad F W X + grad F W Y)^θ + C*N^(-p)

theorem all_sizes {d₀ z : ℕ} {r J β θ p C a : ℝ} (hp : 0 < p) (hc : 0 < C)
    (hl : ∀ᶠ L in atTop, AtSize d₀ r J z β θ p C a L) :
    ∃ K : ℝ, 0 < K ∧ ∀ L : ℕ, 1 ≤ L → AtSize d₀ r J z β θ p K a L := by
  obtain ⟨t,ht⟩ := eventually_atTop.1 hl
  let K := max C (2*((t:ℝ)^2)^p)
  have hk : C ≤ K := le_max_left .. 
  have hk' := hc.trans_le hk
  refine ⟨K,hk',?_⟩
  intro L hL e h hh F X Y hx hy
  let W := G β (energy h)
  let N : ℝ := ((L^2:ℕ):ℝ)
  let g := grad F W X + grad F W Y
  have hg : 0 ≤ g := add_nonneg (grad_nonneg ..) (grad_nonneg ..)
  have hn : 0 < N := by dsimp [N]; have : 0 < L := hL; positivity
  change rightNorm W (bracket X Y) ≤ K*N^a*g^θ + K*N^(-p)
  by_cases hb : t ≤ L
  · exact (ht L hb e h hh F X Y hx hy).trans
      (show C*N^a*g^θ+C*N^(-p) ≤ _ by gcongr)
  have := config_ne e
  have hw : hs W = 1 := hs_G (energy_hermitian _) _
  apply (trivial_pair hw hx hy).trans
  apply le_add_of_nonneg_of_le (by positivity)
  rw [Real.rpow_neg hn.le,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  apply le_trans _ (le_max_right _ _)
  have hnt : N ≤ (t:ℝ)^2 := by
    unfold N
    exact_mod_cast Nat.pow_le_pow_left (le_of_not_ge hb) 2
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn.le hnt hp.le) (by norm_num)

def LedgerBound (d₀ : ℕ) (r J : ℝ) (z : ℕ) (β θ C D R : ℝ) (L : ℕ) : Prop :=
  ∀ (e : Sites (Torus L)) (h : Interaction e), Sheet d₀ r J z h →
    ∀ (F : Tests e) (X Y : Alg e), HC X → HC Y →
    let W := G β (energy h)
    let N : ℝ := (L^2 : ℕ)
    let G₀ := (grad F W X + grad F W Y)^θ
    let E := bank C D N G₀ R
    rightNorm W (bracket X Y) ≤ 6*((1+4*N)*(12*E)) + 2*E

theorem commutators (proof : ∀ (d₀ : ℕ) (r J : ℝ) (z : ℕ) (β : ℝ), 0 < β →
    ∃ θ C : ℝ, 0 < θ ∧ 1 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ L in atTop, LedgerBound d₀ r J z β θ C D R L) :
    TheoremB_statement := by
  intro d₀ r J z β hβ
  obtain ⟨θ,C,hθ,hc,hl⟩ := proof d₀ r J z β hβ
  refine ⟨θ,hθ,?_⟩
  intro p hp
  obtain ⟨D,hd,hD⟩ := hl (4*(p+10)) (by linarith)
  have hc0 : 0 < C := by linarith
  have hK : 0 < 512*priceD C D := mul_pos (by norm_num) (hc0.trans_le (priceD_le D hc))
  have hh : ∀ᶠ L in atTop, AtSize d₀ r J z β θ p (512*priceD C D) (4+C*D) L := by
    filter_upwards [hD,eventually_ge_atTop 1] with L hL hn
    intro e h hs F X Y hx hy
    have hn' : 1 ≤ ((L^2:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ L^2 from one_le_pow₀ hn)
    have hg := add_nonneg (grad_nonneg F (G β (energy h)) X) (grad_nonneg F (G β (energy h)) Y)
    exact bank_total hc hn' (Real.rpow_nonneg hg θ) rfl hp (hL e h hs F X Y hx hy)
  obtain ⟨K,hk,hbound⟩ := all_sizes hp hK hh
  exact ⟨K,4+C*D,hk,by positivity,hbound⟩

end TwoD.J
