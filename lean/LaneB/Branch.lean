import LaneB.Refit
import LaneB.Quad
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}

variable {τ υ ρ μ : Type} [Fintype τ] [DecidableEq τ] [Fintype υ] [DecidableEq υ]
  [Fintype ρ] [DecidableEq ρ] [Fintype μ] [DecidableEq μ]

theorem recover_unfit (v : TwoD.J.Visible)
    (t : Fin v.j ≃ τ) (u : Fin v.z ≃ ι) (w : Fin v.y ≃ κ) {X : Op ((τ × ι) × κ)}
    (hx : v.actual = fitMatrix t u w X)
    (R : Repair v.z v.y) {l m : ℝ} (h : orderWindow l m (withEntrance R v.actual) v.actual) :
    OrderBand l m (marginalRecover (refit R u.symm (Equiv.prodCongr u.symm w.symm)) X) X := by
  have hh : OrderBand l m (marginalRecover R v.actual) v.actual :=
    ⟨Matrix.le_iff.mpr h.1,Matrix.le_iff.mpr h.2⟩
  have hh' : OrderBand l m (fitMatrix t.symm u.symm w.symm (marginalRecover R v.actual))
      (fitMatrix t.symm u.symm w.symm v.actual) :=
    ⟨Matrix.le_iff.mpr ((Matrix.le_iff.mp hh.1).submatrix (fitSpace t.symm u.symm w.symm)),
     Matrix.le_iff.mpr ((Matrix.le_iff.mp hh.2).submatrix (fitSpace t.symm u.symm w.symm))⟩
  rwa [← recover_fit,hx,fit_inverse] at hh'

theorem quad_order {X Y : Op ι} (h : X ≤ Y) (T : Op ι) : quad X T ≤ quad Y T := by
  rw [quad_amp,quad_amp]
  exact mass_mono (amp_mono T h)

theorem test_band {X Y : Op ι} {l m : ℝ} (h : OrderBand l m X Y) (T : Op ι) :
    l * quad Y T ≤ quad X T ∧ quad X T ≤ m * quad Y T := by
  rw [← quad_scale,← quad_scale]
  exact ⟨quad_order h.1 T,quad_order h.2 T⟩

structure Reading (g : Mesh L n h) (f : TwoD.J.Frame e n) (i : Torus n) (b : Bool)
    (D : Op ((τ × ρ) × (υ × μ)) → Alg (doubled e))
    (S₀ : Op ((τ × ρ) × υ)) (S₁ : Op (υ × μ)) (Y : Alg e) : Prop where
  positive : ∀ X, 0 ≤ X → (D X).PosSemidef
  placed : ∀ X, Supported (doubled e) (outputSites g f i) (D X)
  old : ∀ T, Supported e (retained g b (vertex g i) ∅) T →
    ∃ U, quad S₀ U = quad Y T ∧
      ∀ X, quad (D X) (drawn e b (vertex g i) T) = quad (trOut (unassoc X)) U
  new : ∀ c, c ≠ b → ∀ T, Supported e (retained g c (vertex g i) ∅) T →
    ∃ U, quad S₁ U = quad Y T ∧
      ∀ X, quad (D X) (drawn e c (vertex g i) T) = quad (trFirst X) U


end TwoD.B
