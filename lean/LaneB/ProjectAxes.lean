import LaneB.Envelope
import LaneB.Decoupled
import LaneB.PatchProduct
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {a : Axes S} {h r k R D : ℕ} {A B q : ℝ}

def ProjectedAxes (a : Axes S) (R D : ℕ) (q A : ℝ) (V : Alg d) :=
  ∃ (C E T : ℝ) (H : ℝ → Alg d), 0 ≤ C ∧ 0 ≤ E ∧ 0 ≤ T ∧
    q+1+8*C*T+32*E*T ≤ A ∧ Continuous H ∧ V = leftFlow H T ∧
    Supported d a.active V ∧ ∀ t ∈ Set.Ioo 0 T,
      Projected (radialOffset a R) ((-H) t) C E (q+8*C*T) ∧
      Projected (sideOffset a D) ((-H) t) C E (q+8*C*T)

theorem envelope_cost {C E T : ℝ} (hq : 1 ≤ q) (he : 0 ≤ E) (ht : 0 ≤ T)
    (ha : q+1+8*C*T+32*E*T ≤ A) (s : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    Real.exp (q*s)*(2*b*Real.exp (layerCost s C E*T)) ≤ Real.exp (A*((s:ℝ)+1))*b := by
  have h : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  calc
    _ ≤ Real.exp (q*s)*(Real.exp 1*b*Real.exp (layerCost s C E*T)) := by gcongr
    _ = Real.exp (q*s + 1 + layerCost s C E*T)*b := by rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ _ := by
      gcongr
      unfold layerCost
      nlinarith [Nat.cast_nonneg (α := ℝ) s,mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) s),
        show 0 ≤ E*T*(s:ℝ) by positivity]

theorem inverse_envelope {V X : Alg d} {s : ℕ} (hq : 1 ≤ q)
    (hv : ProjectedAxes a R D q A V) (hx : Supported d (envelope a R D s) X) :
    Expanded d (envelope a R D) q (V⁻¹*X*V) (Real.exp (A*((s:ℝ)+1))*‖X‖) := by
  obtain ⟨C,E,T,H,hc,he,ht,ha,hh,rfl,hs,hp⟩ := hv
  rw [envelope_zone] at hx
  have hu := supported_inverse (left_unit hh T) hs
  have hz := support_pair (support_pair hu (supported_mono Finset.inter_subset_left hx)) hs
  have h1 := support_right hc he hq ht hh.neg hp
    (supported_mono Finset.inter_subset_right hx)
  rw [right_inv hh.neg,neg_neg,← left_inv hh] at h1
  exact (expanded_envelope hz h1).relax (envelope_cost hq he ht ha s (norm_nonneg _))

theorem four_envelope (a : Axes S) (r : ℕ) : fourBalls a r = envelope a r 0 := by
  funext j
  ext x
  unfold fourBalls envelope
  rw [Finset.mem_filter,Finset.mem_filter]
  unfold offset
  apply and_congr_right
  intro _
  constructor <;> intro h <;> rcases h with ⟨h,h'⟩ <;> omega

theorem fourSupport {V : Alg d} (hv : ProjectedAxes a r 0 12 A V) :
    TwoD.J.FourSupport a r V A := by
  intro i X hx
  rw [four_envelope] at hx ⊢
  exact inverse_envelope (by norm_num) hv hx

theorem collarSupport {L : ℕ} {a : Axes (Torus L)} {e : Sites (Torus L)} {V : Alg e}
    (hv : ∀ x ∈ probes a r k, ProjectedAxes a (a.R x) (a.d x) 64 A V)
    (hd : ∀ x ∈ probes a r k, ∀ j : ℕ, atSite a x j ⊆ around a x j) :
    TwoD.J.CollarSupport a r k V A := by
  intro x hx j X hX
  exact inverse_envelope (by norm_num) (hv x hx) (supported_mono (hd x hx j) hX)


end TwoD.B
