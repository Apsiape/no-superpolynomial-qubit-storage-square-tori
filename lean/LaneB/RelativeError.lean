import LaneB.Normalize
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

theorem sandwich_difference {F G A B U : Op ι} {e r : ℝ} (he : 0 ≤ e)
    (hu : ‖U‖ ≤ 1) (ha : ‖A‖ ≤ 1) (hg : ‖G‖ ≤ r)
    (hf : ‖F-A‖ ≤ e) (hb : ‖G-B‖ ≤ e) :
    ‖F*U*G-A*U*B‖ ≤ e*r+e := by
  have h1 : ‖(F-A)*U‖ ≤ e :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hu).trans hf)
  have h2 : ‖A*U‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hu).trans ha)
  rw [show F*U*G-A*U*B = (F-A)*U*G+A*U*(G-B) by noncomm_ring]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul h1 hg (norm_nonneg _) he))
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) h2).trans hb)))

theorem sandwich_fixed {A U V : Op ι} (ha : A ∈ unitary (Op ι)) (hv : Commute A V) :
    ‖A*U*Aᴴ-U‖ ≤ 2 * ‖U-V‖ := by
  have h1 : A * V * Aᴴ = V := by rw [hv.eq,mul_assoc,show A*Aᴴ = 1 from ha.2,mul_one]
  let W : unitary (Op ι) := ⟨_,ha⟩
  rw [show A*U*Aᴴ-U = A*(U-V)*Aᴴ-(U-V) by rw [mul_sub,sub_mul,h1]; abel]
  apply (norm_sub_le _ _).trans_eq
  change ‖(W:Op ι) * (U-V) * (↑(star W) : Op ι)‖ + _ = _
  rw [CStarRing.norm_mul_coe_unitary _ (star W),CStarRing.norm_coe_unitary_mul W,two_mul]

theorem relative_short {F G Q A U V : Op ι} {e : ℝ} (he : 0 ≤ e)
    (hu : U ∈ unitary (Op ι)) (hq : Q ∈ unitary (Op ι)) (ha : A ∈ unitary (Op ι))
    (hv : Commute A V) (hf : ‖F-Q‖ ≤ e) (hg : ‖G-Qᴴ‖ ≤ e) :
    ‖F*U*G-U‖ ≤ e*(1+e)+e+2*‖Q-A‖+2*‖U-V‖ := by
  have hQ : ‖Qᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact unitary_bound hq
  have hG : ‖G‖ ≤ 1+e := by
    have hn := norm_sub_norm_le G Qᴴ
    linarith
  have h1 := sandwich_difference he (unitary_bound hu) (unitary_bound hq) hG hf hg
  have h2 : ‖Q*U*Qᴴ-A*U*Aᴴ‖ ≤ 2*‖Q-A‖ := by
    rw [two_mul,← mul_one ‖Q-A‖]
    simpa only [mul_one] using sandwich_difference (norm_nonneg (Q-A)) (unitary_bound hu)
      (unitary_bound ha) hQ le_rfl (show ‖Qᴴ-Aᴴ‖ ≤ ‖Q-A‖ by
        rw [← conjTranspose_sub,Matrix.l2_opNorm_conjTranspose])
  apply (norm_sub_le_norm_sub_add_norm_sub _ (A*U*Aᴴ) _).trans
  exact add_le_add ((norm_sub_le_norm_sub_add_norm_sub _ (Q*U*Qᴴ) _).trans (add_le_add h1 h2))
    (sandwich_fixed ha hv)

end TwoD.B
