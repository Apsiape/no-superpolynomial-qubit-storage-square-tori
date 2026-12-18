import LaneB.ProjectAxes
import LaneB.Drive
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {a : Axes S} {h r k : ℕ} {A B : ℝ} {w : Removal} {D : Drive d}

theorem support_of_drive
    (ht : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ s ∈ D.radii t, ∀ z ∈ D.sites t s,
      ∃ V X : Alg d, D.letter t s z = V⁻¹*X*V ∧ ‖X‖ ≤ D.priceAt t s z ∧
        Supported d (rootBall a h r k z.2 z.1 s) X ∧
        ProjectedAxes a (radial h r k z.2 z.1) (transverse k z.2 z.1) 14 A V) :
    TwoD.J.Support a h r k A D := by
  intro t hu s hs z hz
  obtain ⟨V,X,hx,hm,hp,hv⟩ := ht t hu s hs z hz
  rw [hx]
  exact (inverse_envelope (by norm_num) hv hp).relax
    (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le)

theorem comparison {H J : ℝ → Alg d} (hh : Continuous H) (hj : Continuous J)
    (hp : D.path = fun t => (leftFlow H t)⁻¹ * leftFlow J t)
    (hl : ∀ t ∈ Set.Icc (0:ℝ) 1, pathH D t = similarity (leftFlow H t) (J t - H t))
    (ho : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ s ∈ D.radii t, ∀ z ∈ D.sites t s,
      dropped a h r k z.2 s z.1 w)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ s ∈ D.radii t, ∀ z ∈ D.sites t s,
      D.priceAt t s z ≤ B*Real.exp (-ask A*(s:ℝ)))
    (ht : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ s ∈ D.radii t, ∀ z ∈ D.sites t s,
      ∃ V X : Alg d, D.letter t s z = V⁻¹*X*V ∧ ‖X‖ ≤ D.priceAt t s z ∧
        Supported d (rootBall a h r k z.2 z.1 s) X ∧
        ProjectedAxes a (radial h r k z.2 z.1) (transverse k z.2 z.1) 14 A V) :
    TwoD.J.Comparison a h r k w A B ((leftFlow H 1)⁻¹*leftFlow J 1) :=
  ⟨D,cutFlow hh hj hp hl ho hb,support_of_drive ht⟩


end TwoD.B
