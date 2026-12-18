import LaneA.Budget
import LaneA.Gradient
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.A
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000


/-- Remaining analytic estimate. A single Gibbs-preserving channel is applied to
each of the three material inputs. Score loss is tested against an arbitrary HC. -/
def Regularize (b : Bounds) (β : ℝ) (p : Floor) (C : ℝ) : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (d : Sites S)
    (h : Interaction d), Bounded b β h → ∀ (F : Tests d) (l : Letters d), Frame p.f₀ l →
    ∀ t : ℝ, 1 ≤ t → ∀ (E : Channel Bit (Config d)), thermal (gibbs β (energy h)) E →
    let W := G β (energy h)
    let A := fun i => coeff W (seed E i)
    (∑ i, D p.kind β (energy h) l (A i)) ≤ (4/p.r₀)/t →
    ∃ Q : Channel Bit (Config d), thermal (gibbs β (energy h)) Q ∧
      let B := fun i => coeff W (seed Q i)
      ∀ i, grad F W (B i) ≤ C * Fintype.card S * t^(-xi b) ∧
        ∀ O, HC O → (trace (W*A i*W*O)).re - (trace (W*B i*W*O)).re ≤
          C * Fintype.card S * t^(-alpha b/2)

theorem rate_of_regularize {b : Bounds} {β C : ℝ} {p : Floor} (hc : 0 < C)
    (hreg : Regularize b β p C) : Rate b β p (6*C) := by
  intro S _ _ _ d h hh F δ t _ ht hs
  let _ := config_ne d
  have ht0 := one_pos.trans_le ht
  have hw := G_pd (energy_hermitian h) β
  let W := G β (energy h)
  obtain ⟨l,E,R,hf,he,hs,hd⟩ := to_low_form ht0 hs
  obtain ⟨Q,hq,hb⟩ := hreg S d h hh F l hf t ht E he hd
  let A := fun i => coeff W (seed E i)
  let B := fun i => coeff W (seed Q i)
  obtain ⟨X,hx⟩ := coeff_ratio W hw E (by rwa [G_sq (energy_hermitian h)])
  obtain ⟨Y,hy⟩ := coeff_ratio W hw Q (by rwa [G_sq (energy_hermitian h)])
  have hn : hsSq W = 1 := by rw [← hs_sq,hs_G (energy_hermitian h)];norm_num
  refine ⟨B,Q,R,Y,hq,hy,?_,?_⟩
  · have hlo (i : Axis) := (hb i).2 (obs R i) ((reader_bound R).1 i)
    rw [(bell_score _ _ _ _ _ hw.isHermitian hn hx).2, Fin.sum_univ_three] at hs
    rw [(bell_score _ _ _ _ _ hw.isHermitian hn hy).2, Fin.sum_univ_three]
    have hnn : 0 ≤ C * Fintype.card S * t^(-alpha b/2) := by positivity
    have h0 := hlo 0
    have h1 := hlo 1
    have h2 := hlo 2
    unfold obs at h0 h1 h2
    unfold W at *
    linarith only [hs,h0,h1,h2,hnn]
  · rw [grad_ratio F W hy,Fin.sum_univ_three]
    have h0 := (hb 0).1
    have h1 := (hb 1).1
    have h2 := (hb 2).1
    unfold W
    linarith only [h0,h1,h2]


def UniformRegularize : Prop :=
  ∀ (b : Bounds) (β : ℝ), 0 < β → ∀ p : Floor, ∃ C : ℝ, 0 < C ∧ Regularize b β p C

theorem rate_bridge (h : UniformRegularize) : UniformRate := by
  intro b β hb p
  obtain ⟨C,hc,hr⟩ := h b β hb p
  exact ⟨_, mul_pos (by norm_num : (0:ℝ)<6) hc,rate_of_regularize hc hr⟩

end TwoD.A
