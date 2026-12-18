import LaneB.Expectation
import LaneB.SweepStep
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


theorem swept_support (W X : Alg d) (t : Finset S) :
    Supported d tᶜ (expect W (swept t X)) := by
  apply support_iff_miss.mpr
  intro x hx a c
  have hxt : x ∈ t := by simpa using hx
  let A := unitAt d x a c
  have h : Disjoint tᶜ ({x} : Finset S) := by simpa
  have h1 := (exchange_away (unit_supported x a c) h).1
  let U := siteSwap d t
  let V := siteSwap d tᶜ
  have h2 : U*V = siteSwap d Finset.univ := by
    rw [exchange_union d disjoint_compl_right,Finset.union_compl]
  have h3 : V*U = siteSwap d Finset.univ := by
    simpa only [U,V,conjTranspose_mul,exchange_adj] using congrArg Matrix.conjTranspose h2
  have h4 : U * liftR (Config d) A * U = (1:Alg d) ⊗ₖ A := by
    have g : V * liftR (Config d) A * V = liftR (Config d) A := by
      have k : Commute V (liftR (Config d) A) := h1
      rw [k.eq,mul_assoc,show V*V = 1 from exchange_sq d _,mul_one]
    calc
      _ = U * (V * liftR (Config d) A * V) * U := by rw [g]
      _ = (U*V) * liftR (Config d) A * (V*U) := by simp only [mul_assoc]
      _ = _ := by rw [h2,h3,liftR,exchange_all]
  have h5 : Commute (liftR (Config d) X) (U * liftR (Config d) A * U) := by
    rw [h4]
    show _ * _ = _ * _
    rw [liftR,← mul_kronecker_mul,← mul_kronecker_mul,one_mul,mul_one,mul_one,one_mul]
  have hu : U*U = 1 := exchange_sq d t
  have g := congrArg (fun T => U * T * U) h5.eq
  apply expect_commute
  show U * liftR (Config d) X * U * liftR (Config d) A = _
  simp only [mul_assoc,← mul_assoc U U,hu,one_mul,mul_one] at g
  simpa only [swept,U,mul_assoc,A] using g

def sweepC (b : Bounds) (R : ℕ) :=
  max 1 (max (weightCost b * perimeterRate b R) (sweepFactor b))

set_option maxHeartbeats 600000 in
theorem sweep (d₀ : ℕ) (r J : ℝ) (z : ℕ) (β : ℝ) (hβ : 0 < β) :
    ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ ∀ (L : ℕ) (e : Sites (Torus L))
      (h : Interaction e), Sheet d₀ r J z h →
      ∀ (F : Tests e) X, HC X → ∀ x s, s ≤ L → ∃ Y, HC Y ∧ Supported e (sq x s)ᶜ Y ∧
      let W := G β (energy h)
      closeTo W X Y (C*vol (Torus L)*Real.exp (C*(s+1))*(grad F W X)^θ) := by
  let b := boxBounds 2 d₀ r J z β
  let R := ⌈r⌉₊
  let C := sweepC b R
  have hc : 0 < C := one_pos.trans_le (le_max_left _ _)
  refine ⟨C,alpha b / 2,hc,half_pos (alpha_pos b),?_⟩
  intro L e h hh F X hx x s hs
  let := config_ne e
  let W := G β (energy h)
  let t := sq x s
  have ht : Initial x s t := ⟨Finset.Subset.refl _,fun _ _ _ hz _ => hz⟩
  have hw : trace (Wᴴ*W) = 1 := by
    rw [(G_pd (energy_hermitian h) β).isHermitian.eq,G_sq (energy_hermitian h),
      trace_gibbs (energy_hermitian h)]
  have hg := grad_nonneg F W X
  refine ⟨expect W (swept t X),pull_HC _ (expect_one W hw).le (swept_hc t hx),
    swept_support W X t,?_⟩
  have he := expect_contract W W hw (liftR (Config e) X - swept t X)
  rw [expect_sub,expect_lift W X hw] at he
  apply he.trans
  apply (sweep_steps hh (sheet_bounded hβ hh) ht hs F hx).trans
  have hm : (t.card:ℝ) ≤ vol (Torus L) := Nat.cast_le.mpr (Finset.card_le_univ _)
  have hf : sweepFactor b ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hp : weightCost b * perimeterRate b R ≤ C :=
    (le_max_left _ _).trans (le_max_right _ _)
  have ha : weightCost b * (perimeterRate b R * s) ≤ C*(s+1) := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (by linarith) hc.le)
  change t.card * stepCost b R s (grad F W X) ≤
    C * vol (Torus L) * Real.exp (C*(s+1)) * (grad F W X)^(alpha b / 2)
  unfold stepCost
  rw [← mul_assoc,← mul_assoc]
  have hv : 0 ≤ vol (Torus L) := Nat.cast_nonneg _
  rw [show C * vol (Torus L) * Real.exp (C*(s+1)) =
    vol (Torus L)*Real.exp (C*(s+1))*C by ring]
  have := sweepFactor_nn b
  gcongr


end TwoD.B
