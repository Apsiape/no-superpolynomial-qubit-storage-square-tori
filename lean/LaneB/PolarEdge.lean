import LaneB.PolarPath
import LaneB.PolarStrip
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

theorem polar_back {K W : Op ι} (hk : K.IsHermitian) (hw : IsUnit W)
    (hs : W.IsHermitian) :
    ce K (-(1/2)) * ce (zLog (dressed K W)) (-(1/2)) = W⁻¹ * (zPolar (dressed K W))ᴴ := by
  let P := zLog (dressed K W)
  let V := zPolar (dressed K W)
  have hu : V * Vᴴ = 1 := (zPolar_unitary (dressed_unit hk hw)).2
  have he : ce P (1/2) * ce K (1/2) = V * W := (polar_edge hk hw).trans (by rw [hs.eq])
  have h1 : (ce P (1/2) * ce K (1/2)) * (W⁻¹ * Vᴴ) = 1 := by
    rw [he,mul_assoc,← mul_assoc W,Matrix.mul_nonsing_inv _ (W.isUnit_iff_isUnit_det.mp hw),
      one_mul,hu]
  have h2 : (ce K (-(1/2)) * ce P (-(1/2))) * (ce P (1/2) * ce K (1/2)) = 1 := by
    rw [mul_assoc,← mul_assoc (ce P _),ce_pair_left,one_mul,ce_pair_left]
  exact left_inv_eq_right_inv h2 h1

theorem polar_top {A B W : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hw : IsUnit W) (hs : W.IsHermitian) (t : ℝ) :
    polarPath A B W (1/2+t*Complex.I) =
      wave (zLog (dressed A W)) t *
        (zPolar (dressed A W) * (W * echo A B (-t) * W⁻¹) * (zPolar (dressed B W))ᴴ) *
        wave (zLog (dressed B W)) (-t) := by
  have h1 (P : Op ι) : ce P (1/2+t*Complex.I) = wave P t * ce P (1/2) := by
    rw [wave_eq,← ce_add,add_comm]
  have h2 (P : Op ι) : ce P (-(1/2+t*Complex.I)) = wave P (-t) * ce P (-(1/2)) := by
    rw [wave_eq,← ce_add,neg_add_rev,Complex.ofReal_neg,neg_mul]
  have h3 (P : Op ι) : ce P (-(1/2+t*Complex.I)) = ce P (-(1/2)) * wave P (-t) := by
    rw [wave_eq,← ce_add,neg_add,Complex.ofReal_neg,neg_mul]
  rw [polarPath,h1,ce_add A,h2 B,h3,← wave_eq A,
    mul_assoc (wave _ _),← mul_assoc (ce (zLog (dressed A W)) _),
    show ce (zLog (dressed A W)) (1/2) * ce A (1/2) = _ from polar_edge ha hw,
    hs.eq,mul_assoc (wave B _),← mul_assoc (ce B _),polar_back hb hw hs,echo,neg_neg]
  simp only [mul_assoc]

theorem polar_top_norm {A B W : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hw : IsUnit W) (hs : W.IsHermitian) (t : ℝ) :
    ‖polarPath A B W (1/2+t*Complex.I)‖ = ‖W * echo A B (-t) * W⁻¹‖ := by
  let U : unitary (Op ι) := ⟨_,wave_unitary (zLog_herm (dressed A W)) t⟩
  let V : unitary (Op ι) := ⟨_,wave_unitary (zLog_herm (dressed B W)) (-t)⟩
  let R : unitary (Op ι) := ⟨_,zPolar_unitary (dressed_unit ha hw)⟩
  let S : unitary (Op ι) := ⟨_,zPolar_unitary (dressed_unit hb hw)⟩
  rw [polar_top ha hb hw hs,CStarRing.norm_mul_coe_unitary _ V,CStarRing.norm_coe_unitary_mul U]
  change ‖(R:Op ι) * _ * ((star S : unitary (Op ι)) : Op ι)‖ = _
  rw [CStarRing.norm_mul_coe_unitary _ (star S),CStarRing.norm_coe_unitary_mul R]

theorem polar_at_half {A B W : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hw : IsUnit W) (hs : W.IsHermitian) :
    polarPath A B W (1/2) = zPolar (dressed A W) * (zPolar (dressed B W))ᴴ := by
  simpa only [Complex.ofReal_zero,zero_mul,add_zero,neg_zero,wave_zero,echo,mul_one,one_mul,
    Matrix.mul_nonsing_inv W (W.isUnit_iff_isUnit_det.mp hw)] using polar_top ha hb hw hs 0

end TwoD.B
