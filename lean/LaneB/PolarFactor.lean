import LaneB.Bands
import LaneB.EchoScale
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

def zGram (A : Op ι) := A * Aᴴ

def zLog (A : Op ι) := CFC.log (zGram A)

def zRoot (A : Op ι) := ce (zLog A) (1/2)

def zPolar (A : Op ι) := (zRoot A)⁻¹ * A

theorem zGram_pos {A : Op ι} (ha : IsUnit A) : IsStrictlyPositive (zGram A) :=
  ⟨(Matrix.posSemidef_self_mul_conjTranspose A).nonneg,ha.mul ha.star⟩

theorem zLog_herm (A : Op ι) : (zLog A).IsHermitian :=
  IsSelfAdjoint.log

theorem zRoot_pd (A : Op ι) : (zRoot A).PosDef := by
  have he : (1:ℂ)/2 = ↑((1:ℝ)/2) := by norm_num
  rw [zRoot,he,ce_real]
  exact boltz_pd (zLog_herm _) _

theorem zRoot_sq {A : Op ι} (ha : IsUnit A) : zRoot A * zRoot A = zGram A := by
  rw [zRoot,← ce_add,show (1:ℂ)/2 + 1/2 = 1 by norm_num,ce,one_smul,zLog]
  exact CFC.exp_log _ (zGram_pos ha)

theorem zRoot_left (A : Op ι) : zRoot A * zPolar A = A := by
  rw [zPolar,← mul_assoc,Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp
    (zRoot_pd _).isUnit),one_mul]

theorem zPolar_unitary {A : Op ι} (ha : IsUnit A) : zPolar A ∈ unitary (Op ι) := by
  have h1 : zPolar A * (zPolar A)ᴴ = 1 := by
    have hi := (zRoot_pd A).isUnit
    have he := Matrix.nonsing_inv_mul _ ((zRoot A).isUnit_iff_isUnit_det.mp hi)
    have h2 : zGram A = zRoot A * (zRoot A)ᴴ := by
      rw [(zRoot_pd _).isHermitian.eq,zRoot_sq ha]
    rw [zPolar,conjTranspose_mul,mul_assoc,← mul_assoc A,← zGram,h2,
      ← mul_assoc (zRoot A)⁻¹,← mul_assoc,he,one_mul,← conjTranspose_mul,he,conjTranspose_one]
  exact ⟨mul_eq_one_comm.mp h1,h1⟩

theorem zPolar_right {A : Op ι} (ha : IsUnit A) : A * (zPolar A)ᴴ = zRoot A := by
  have he : zPolar A * (zPolar A)ᴴ = 1 := (zPolar_unitary ha).2
  calc
    _ = zRoot A * zPolar A * (zPolar A)ᴴ := by rw [zRoot_left]
    _ = _ := by rw [mul_assoc,he,mul_one]

theorem zPolar_adj {A : Op ι} (ha : IsUnit A) : zPolar A * Aᴴ = zRoot A := by
  have h := congrArg Matrix.conjTranspose (zPolar_right ha)
  rw [conjTranspose_mul,conjTranspose_conjTranspose,(zRoot_pd _).isHermitian.eq] at h
  exact h

def dressed (K W : Op ι) := boltz (1/2) K * W

theorem dressed_unit {K W : Op ι} (hk : K.IsHermitian) (hw : IsUnit W) :
    IsUnit (dressed K W) := (boltz_pd hk _).isUnit.mul hw

theorem polar_edge {K W : Op ι} (hk : K.IsHermitian) (hw : IsUnit W) :
    zRoot (dressed K W) * ce K (1/2) = zPolar (dressed K W) * Wᴴ := by
  have he : boltz (1/2) K * ce K (1/2) = 1 := by
    rw [show (1:ℂ)/2 = ↑((1:ℝ)/2) by norm_num,ce_real,← boltz_add,add_neg_cancel]
    simp [boltz,NormedSpace.exp_zero]
  have hf : (dressed K W)ᴴ = Wᴴ * boltz (1/2) K := by
    rw [dressed,conjTranspose_mul,(boltz_herm hk _).eq]
  rw [← zPolar_adj (dressed_unit hk hw),hf,mul_assoc,mul_assoc,he,mul_one]

end TwoD.B
