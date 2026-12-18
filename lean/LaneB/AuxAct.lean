import LaneB.AuxOrder
import LaneB.AuxSplit
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {τ : Type} [Fintype τ] [DecidableEq τ]

theorem rightAct_column {R : Channel ι (ι × κ)} {X : Op (ι × κ)}
    (h : ∀ A, R.act A = amp X (liftR κ A)) (D : Op (τ × ι)) :
    unassoc (rightAct R D) = amp (surround τ X) (liftR κ D) := by
  have he : rightAct R D = amp (external τ X) (reassoc (liftR κ D)) := by
    ext ⟨a,i⟩ ⟨b,j⟩
    change R.act (subBlock D a b) i j =
      subBlock (((1:Op τ) ⊗ₖ X)*reassoc (liftR κ D)*((1:Op τ) ⊗ₖ X)ᴴ) a b i j
    rw [subBlock_mul,h,amp]
    rfl
  rw [he,amp,unassoc_mul,unassoc_mul,unassoc_adj,unassoc_reassoc]
  rfl

theorem modified_column {X : Op (ι × κ)} {T : Op ι}
    (h : (1+T)ᴴ * trOut (Xᴴ*X) * (1+T) = 1) :
    ∃ R : Channel ι (ι × κ), ∀ (τ : Type) [Fintype τ] [DecidableEq τ] (D : Op (τ × ι)),
      unassoc (rightAct R D) =
        amp (surround τ X) (liftR κ (amp (1+external τ T) D)) := by
  obtain ⟨R,hr⟩ := column_channel ((column_change X (1+T)).trans h)
  refine ⟨R,?_⟩
  intro τ _ _ D
  rw [rightAct_column hr,surround_mul,surround_lift,map_add,external_one,amp_mul,lift_amp]

theorem outer_corrected {X : Op (ι × κ)} {D : Op (τ × ι)} {T : Op ι} (hd : IsUnit D)
    {Y : Op ((τ × ι) × κ)} (hy : 0 ≤ Y) {a b : ℝ} (hb : 0 ≤ b)
    (h0 : (1+T)ᴴ * trOut (Xᴴ*X) * (1+T) = 1)
    (h : ‖auxRelative D T‖ ≤ a) (ha : 3*a ≤ 1)
    (h1 : Close b (amp (surround τ X) (liftR κ (zGram D))) Y) :
    ∃ R : Channel ι (ι × κ), Close (3*a+b+3*a*b) (unassoc (rightAct R (zGram D))) Y := by
  obtain ⟨R,hr⟩ := modified_column h0
  refine ⟨R,?_⟩
  rw [hr]
  have hn := (norm_nonneg _).trans h
  change ‖similarity D (external τ T)‖ ≤ a at h
  exact close_trans (by positivity) ha hb hy
    (close_amp _ (close_lift (correction_close hd h (by linarith)))) h1


end TwoD.B
