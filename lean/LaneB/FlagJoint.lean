import LaneB.Erasure
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {τ : Type} [Fintype τ] [DecidableEq τ]

def flagged (z : ℝ) (T : Op (ι × κ)) (D : Op ι) :=
  flagSide ((1-4*z) • T) ((4*z) • D)

theorem flagged_exact (z : ℝ) (T : Op (ι × κ)) : trOut (flagged z T (trOut T)) = trOut T := by
  rw [flagged,flagSide_out,trOut_smul,← add_smul,sub_add_cancel,one_smul]

theorem flag_joint {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1/8)
    {S : Op (ι × (κ × τ))} {A : Op (ι × κ)} {B : Op (ι × τ)}
    (hs : 0 ≤ S) (ha : 0 ≤ A) (hb : 0 ≤ B) (he : trOut A = trOut B)
    (hx : Close z (sideX S) A) (hy : Close z (sideY S) B) :
    ∃ W : Op (ι × (Option κ × Option τ)), 0 ≤ W ∧
      sideX W = flagged z A (trOut A) ∧ sideY W = flagged z B (trOut B) ∧
      trOut W = trOut A := by
  obtain ⟨hA,_,ha',_⟩ := flag_sectors z hz hz' A _ ha.posSemidef hx
  obtain ⟨hB,_,hb',_⟩ := flag_sectors z hz hz' B _ hb.posSemidef hy
  obtain ⟨_,hD,_,hd⟩ := flag_sectors z hz hz' (trOut B) (trOut S)
    (trOut_pos hb).posSemidef (common_exterior he hx)
  let W := joinFlags (flagQ z • S) (slack z A (sideX S))
    (slack z B (sideY S)) (remainder z (trOut B) (trOut S))
  have hw : 0 ≤ W := joinFlags_pos (smul_nonneg (flag_nonneg hz hz') hs)
    hA.nonneg hB.nonneg hD.nonneg
  have h1 : sideX (flagQ z • S) = flagQ z • sideX S :=
    trOut_smul _ (unassoc S)
  have h2 : sideY (flagQ z • S) = flagQ z • sideY S :=
    trOut_smul _ (unassoc (exchange S))
  have h3 : sideX W = flagged z A (trOut A) := by
    unfold W
    rw [joinFlags_x,h1,ha',trOut_slack,tr_sideY,hd,flagged,he]
  refine ⟨W,hw,h3,?_,?_⟩
  · unfold W
    rw [joinFlags_y,h2,hb',trOut_slack,tr_sideX,he,hd,flagged]
  · rw [← tr_sideX,h3,flagged_exact]


end TwoD.B
