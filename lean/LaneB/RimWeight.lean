import LaneB.CoastCoordinates
import LaneB.PolarRegion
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
theorem sim_by_gram {A X : Op ι} (ha : IsUnit A) {x : ℝ} (hx : 0 ≤ x)
    (h : amp X (zGram A) ≤ x^2 • zGram A) : ‖similarity A X‖ ≤ x := by
  rw [similarity_apply,mul_assoc]
  apply relative_norm ha hx
  simpa only [amp,zGram,conjTranspose_mul,mul_assoc] using h

theorem sim_transfer {A B X : Op ι} (ha : IsUnit A) (hb : IsUnit B)
    (he : zGram A = zGram B) {x : ℝ} (h : ‖similarity A X‖ ≤ x) :
    ‖similarity B X‖ ≤ x := by
  apply sim_by_gram hb ((norm_nonneg _).trans h)
  rw [← he]
  exact weighted_amp_bound ha h

theorem sim_trace [Nonempty κ] {W : Op (ι × κ)} (hw : W.PosDef) {X : Op ι} {x : ℝ}
    (h : ‖similarity W (liftR κ X)‖ ≤ x) : ‖similarity (traceRoot W) X‖ ≤ x := by
  apply sim_by_gram (trace_root_pd hw).isUnit ((norm_nonneg _).trans h)
  have ht := trOut_mono (weighted_amp_bound hw.isUnit h)
  have he : amp (liftR κ X) (W*Wᴴ) = zGram (liftR κ X * W) := by
    simp only [amp,zGram,conjTranspose_mul,mul_assoc]
  rw [he,column_marginal,trOut_smul,trace_root_eq] at ht
  exact ht

theorem sim_in_basis (q : ι ≃ κ) {D : Op κ} (hd : IsUnit D) (X : Op κ) :
    ‖similarity D X‖ = ‖similarity (inBasis q D) (inBasis q X)‖ := by
  rw [← basis_sim q hd,basis_norm]

theorem sim_lift {Y : Op ι} (_hy : IsUnit Y) (X : Op ι) :
    ‖similarity (liftR κ Y) (liftR κ X)‖ ≤ ‖similarity Y X‖ := by
  rw [similarity_apply,← lift_inv,← lift_mul,← lift_mul]
  exact lift_norm _

theorem Retained.cap {b : CoastParams} {u : Finset S} {D H X : Alg d} (hd : Retained b k u D)
    (hh : IsUnit H) (hc : Commute X H) : ‖similarity (H*D) X‖ ≤ (b.weight k)^2 * ‖X‖ := by
  rw [similarity_pair hh hd.unit,similarity_fixed hh hc,pow_two]
  exact similarity_price (mul_le_mul hd.inv hd.norm (norm_nonneg _)
    (zero_le_one.trans (b.weight_ge k)))

theorem basis_root_support (q : Config d ≃ ι) {u : Finset S} {D : Op ι}
    (hd : Supported d u (inBasis q D)) : Supported d u (inBasis q (zRoot D)) := by
  have ht : Supported d u (inBasis q (zGram D)) := by
    rw [zGram,inBasis_mul,inBasis_adj]
    exact support_pair hd (supported_adjoint hd)
  apply support_iff_miss.mpr
  intro x hx i j
  have hc := (support_iff_miss.mp ht x hx i j)
  generalize he : unitAt d x i j = U at hc ⊢
  have hg := inBasis_back q U
  rw [← hg,basis_comm] at hc ⊢
  rw [zroot_half]
  exact commute_boltz (hc.cfc_real Real.log).symm _ |>.symm

theorem trace_free {q : Config d ≃ (ι × κ)} {W : Op (ι × κ)} {u : Finset S}
    (hw : W.PosDef) (hs : Supported d u (inBasis q W)) {X : Op ι}
    (hx : Supported d uᶜ (lay q X)) : Commute X (traceRoot W) ∧ Commute (liftR κ X) W := by
  have hc := lay_adjoint_comm ((supported_prod _ _ _ _ hx hs).2 disjoint_compl_left)
  have ht : Commute (liftR κ X) (W*Wᴴ) := by
    rw [hw.isHermitian.eq]
    exact hc.mul_right hc
  exact ⟨((trace_commute ht).symm.cfcₙ_nnreal NNReal.sqrt).symm,hc⟩

end TwoD.B

