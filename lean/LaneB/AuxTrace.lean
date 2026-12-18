import LaneB.AuxColumn
import LaneB.ColumnChannel
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {τ : Type} [Fintype τ] [DecidableEq τ]

theorem surround_out (W : Op (ι × κ)) :
    trOut (surround τ W) = external τ (trOut W) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  change (∑ k, (1 : Op τ) a b * W (i,k) (j,k)) = (1 : Op τ) a b * ∑ k, W (i,k) (j,k)
  rw [Finset.mul_sum]

theorem column_marginal (M : Op ι) (X : Op (ι × κ)) :
    trOut (zGram (liftR κ M * X)) = M * trOut (X*Xᴴ) * Mᴴ := by
  have h := column_change Xᴴ Mᴴ
  rw [lift_adj,← conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_conjTranspose,
    conjTranspose_conjTranspose] at h
  exact h

theorem register_trace {Y : Op ι} {W : Op (ι × κ)} {P : Op (τ × ι)}
    (hp : trOut (W*Wᴴ) = Y*Yᴴ) (hw : Commute (surround τ W) (liftR κ P)) (he : Commute (external τ Y) P) (G : Op (τ × ι)) :
    trOut (zGram (liftR κ G * (surround τ W*liftR κ P))) =
      zGram (G*(external τ Y*P)) := by
  rw [hw.eq,← mul_assoc,← lift_mul,column_marginal,← surround_adj,← surround_mul,
    surround_out,hp,external_mul,external_adj,he.eq,zGram]
  simp only [mul_assoc,conjTranspose_mul]

theorem marginal_close {Y : Op ι} {W : Op (ι × κ)} {P : Op (τ × ι)}
    (hp : trOut (W*Wᴴ) = Y*Yᴴ) (hw : Commute (surround τ W) (liftR κ P))
    (he : Commute (external τ Y) P) {G : Op (τ × ι)} {a : ℝ}
    {R : Channel ι (ι × κ)}
    (h : Close a (unassoc (rightAct R (zGram (G*(external τ Y*P)))))
      (zGram (liftR κ G * (surround τ W*liftR κ P)))) :
    let Z := zGram (liftR κ G * (surround τ W*liftR κ P))
    Close a (marginalRecover R Z) Z := by
  dsimp only [marginalRecover]
  rw [register_trace hp hw he]
  exact h


end TwoD.B
