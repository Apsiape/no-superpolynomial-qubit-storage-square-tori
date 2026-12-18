import LaneD.FilteredCoast
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

theorem normalize_near {X Y : Op ι} {δ : ℝ} (hx : hs X = 1) (h : hs (X-Y) ≤ δ) (hd : δ < 1) :
    ∃ t : ℝ, hs (t • Y) = 1 ∧ hs (X - t • Y) ≤ 2*δ := by
  have h₁ := norm_sub_norm_le (vecHS X) (vecHS Y)
  have h₂ := abs_norm_sub_norm_le (vecHS Y) (vecHS X)
  rw [norm_sub_rev] at h₂
  simp only [← map_sub,vecHS_norm,hx] at h₁ h₂
  have hp : 0 < hs Y := by linarith
  let Z := (hs Y)⁻¹ • Y
  have hz : hs Z = 1 := by
    unfold Z
    rw [hs_real_smul,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  refine ⟨_,hz,(hs_split X Y Z).trans ?_⟩
  have he : Y-Z = (hs Y-1) • Z := by unfold Z; rw [sub_smul,one_smul,smul_inv_smul₀ hp.ne']
  rw [he,hs_real_smul,hz,mul_one]
  linarith

theorem exterior_extract {P : Finset S} {K A B : Alg d}
    (he : K = A+B) (ha : Supported d P A) (hb : Supported d Pᶜ B)
    (hh : B.IsHermitian) {Y : Op (Config d × κ)} (hy : Outside (d := d) P Y) :
    ∃ Z, Outside (d := d) (κ := κ) P Z ∧
      liftR κ (G 1 K) * Y = Z * liftR κ (boltz (1/2) K) := by
  let c := (Real.sqrt (partition 1 K))⁻¹
  let V := boltz (1/2) B
  let W := boltz (1/2) A
  have hw := supp_boltz ha (1/2)
  have hv := supp_boltz hb (1/2)
  have hi := (boltz_pd hh (1/2)).isUnit
  have hx : boltz (1/2) K = V*W := by
    rw [he,add_comm,TwoD.B.boltz_pair ((supported_prod _ _ _ _ hb ha).2 disjoint_compl_left)]
  have hg : G 1 K = c • (V*W) := by rw [G,hx]
  refine ⟨c • (liftR κ V * Y * liftR κ V⁻¹),?_,?_⟩
  · intro T ht
    exact ((absorb_outside hv hy T ht).mul_right
      (lift_disjoint disjoint_compl_right ht (supported_inverse hi hv))).smul_right _
  rw [hg,hx,show liftR κ (c • (V*W)) = c • liftR κ (V*W) from
    map_smul ((liftC κ).restrictScalars ℝ) c _,lift_mul,smul_mul_assoc,smul_mul_assoc,
    ← mul_assoc _ (liftR κ V) (liftR κ W),mul_assoc _ (liftR κ V⁻¹),← lift_mul V⁻¹ V,
    inv_l hi,TwoD.B.lift_one,mul_one,mul_assoc,(hy _ hw).eq,mul_assoc]

end TwoD.D
