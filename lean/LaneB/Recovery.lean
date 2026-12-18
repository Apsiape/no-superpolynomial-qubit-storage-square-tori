import LaneB.Normalize
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

def shortRec (G Y : Op ι) (W : Op (ι × κ)) :=
  zRoot (liftR κ G * W) * liftR κ (zRoot (G*Y))⁻¹

def coreRec (Y : Op ι) (W : Op (ι × κ)) := W * liftR κ Y⁻¹

def linkRec (G Y : Op ι) (W : Op (ι × κ)) :=
  (zPolar (liftR κ G * W))ᴴ * liftR κ (zPolar (G*Y))

def priorRec (G Y : Op ι) (W : Op (ι × κ)) := W * linkRec G Y W * liftR κ Y⁻¹

theorem zRoot_factor {A : Op ι} (ha : IsUnit A) : (zRoot A)ᴴ * zRoot A = A * Aᴴ := by
  rw [(zRoot_pd _).isHermitian.eq,zRoot_sq ha,zGram]

theorem core_gram {Y : Op ι} {W : Op (ι × κ)} (hy : IsUnit Y)
    (hp : trOut (Wᴴ*W) = Yᴴ*Y) : trOut ((coreRec Y W)ᴴ * coreRec Y W) = 1 :=
  normalize_columns _ _ hy hp

theorem link_unit {G Y : Op ι} {W : Op (ι × κ)} (hg : IsUnit G) (hy : IsUnit Y) (hw : IsUnit W) :
    linkRec G Y W ∈ unitary (Op (ι × κ)) := by
  have he := zPolar_unitary ((lift_unit (κ := κ) hg).mul hw)
  let U : unitary (Op (ι × κ)) := ⟨_,he⟩
  exact Submonoid.mul_mem _ (star U).property (lift_unitary (zPolar_unitary (hg.mul hy)))

theorem short_gram {G Y : Op ι} {W : Op (ι × κ)} (hg : IsUnit G) (hy : IsUnit Y)
    (hw : IsUnit W) (hp : trOut (W*Wᴴ) = Y*Yᴴ) :
    trOut ((shortRec G Y W)ᴴ * shortRec G Y W) = 1 := by
  apply normalize_columns _ _ (zRoot_pd _).isUnit
  rw [zRoot_factor ((lift_unit hg).mul hw),zRoot_factor (hg.mul hy),
    conjTranspose_mul,conjTranspose_mul,← lift_adj,liftR,liftR,
    ← mul_assoc,trOut_right,mul_assoc,trOut_left,hp]
  simp only [mul_assoc]

theorem short_first {G Y : Op ι} {W : Op (ι × κ)} (hg : IsUnit G) (hy : IsUnit Y)
    (hw : IsUnit W) :
    shortRec G Y W = liftR κ G * priorRec G Y W * (liftR κ G)⁻¹ := by
  rw [shortRec,← zPolar_right ((lift_unit hg).mul hw),← zPolar_right (hg.mul hy),
    Matrix.mul_inv_rev,Matrix.mul_inv_rev,← unitary_inv (zPolar_unitary (hg.mul hy)),
    Matrix.nonsing_inv_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp
      (IsUnit.of_mul_eq_one _ (zPolar_unitary (hg.mul hy)).2)),
    lift_mul,lift_mul,← lift_inv,priorRec,linkRec]
  simp only [mul_assoc]

theorem short_last {G Y : Op ι} {W : Op (ι × κ)} (hg : IsUnit G) (hy : IsUnit Y)
    (hw : IsUnit W) (hY : Y.IsHermitian) (hW : W.IsHermitian) :
    shortRec G Y W =
      zPolar (liftR κ G * W) * coreRec Y W * liftR κ (zPolar (G*Y))ᴴ := by
  rw [shortRec,← zPolar_adj ((lift_unit hg).mul hw),← zPolar_adj (hg.mul hy),
    Matrix.mul_inv_rev,unitary_inv (zPolar_unitary (hg.mul hy)),
    conjTranspose_mul,conjTranspose_mul,hY.eq,hW.eq,Matrix.mul_inv_rev,
    lift_mul,lift_mul,← lift_adj,coreRec]
  have he := inv_r (hg.star : IsUnit Gᴴ)
  rw [Matrix.star_eq_conjTranspose] at he
  simp only [mul_assoc]
  rw [← mul_assoc (liftR κ Gᴴ),← lift_mul,he,lift_one,one_mul]

end TwoD.B
