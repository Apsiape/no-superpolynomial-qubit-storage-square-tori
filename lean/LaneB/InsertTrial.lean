import LaneB.Branch
import LaneB.Insertion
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

theorem insertion {i : Torus n} {b : Bool} {G₀ Z : Alg e} (v : TwoD.J.Visible)
    (t : Fin v.j ≃ υ) (u : Fin v.z ≃ ι) (w : Fin v.y ≃ (κ × ρ))
    {X : Op (τ × ((υ × ι) × (κ × ρ)))} (hx : 0 ≤ X)
    (hv : v.actual = fitMatrix t u w (trFirst X))
    (Q : Channel (ι × (κ × ρ)) μ)
    {D : Op ((τ × ρ) × (υ × μ)) → Alg (doubled e)}
    (hd : Reading g f i b D (trOut (unassoc (keepOld X))) (rightAct Q (reassoc (trFirst X)))
      (G₀ * Z * G₀ᴴ)) :
    TwoD.J.Insertion g f i b G₀ Z v := by
  constructor
  · rw [hv,trFirst_eq]
    exact (trOut_pos (hx.posSemidef.submatrix Prod.swap).nonneg).posSemidef.submatrix (fitSpace t u w)
  intro R l m hl hm h
  have hw := recover_unfit v t u w hv R h
  have hi : OrderBand 1 1 (trFirst X) (trFirst X) := by simp [OrderBand]
  obtain ⟨hp,ho,hn⟩ := trial_apply _ Q hx zero_lt_one zero_lt_one hl hm hi hw
  simp only [inv_one,mul_one,one_mul] at hn
  refine ⟨_,hd.positive _ hp,hd.placed _,?_⟩
  intro c T hT
  dsimp only
  split
  · next he =>
      subst c
      obtain ⟨U,hu,ht⟩ := hd.old T hT
      rw [ht,ho,hu]
  · next he =>
      obtain ⟨U,hu,ht⟩ := hd.new c he T hT
      rw [ht,← hu]
      exact test_band hn _


end TwoD.B
