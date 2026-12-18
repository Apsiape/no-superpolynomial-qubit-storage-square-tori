import LaneB.Replace
import LaneB.OrderBand
import LaneB.PolarFactor
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}

variable {W : Alg e} {C ε η : ℝ} {s : Finset (Torus L)}

theorem rel_congruence {A B : Op ι} {x : ℝ} (hb : IsUnit B)
    (hx : ‖rel B A - 1‖ ≤ x) (ht : x < 1) (D : Op ι) :
    OrderBand ((1-x)^2) ((1+x)^2) (zGram (D*A)) (zGram (D*B)) := by
  obtain ⟨hl,hu⟩ := relative_order A B x hb hx ht
  have he (X : Op ι) : zGram (D*X) = amp D (X*Xᴴ) := by
    simp only [zGram,amp,conjTranspose_mul,mul_assoc]
  rw [he,he,OrderBand,← amp_scalar,← amp_scalar]
  exact ⟨amp_mono D (psd_iff.mp hl),amp_mono D (psd_iff.mp hu)⟩

theorem frame_close {A B : Op ι} {x : ℝ} (hx : 0 ≤ x) (ht : x ≤ 1/2) (ha : mass A = 1)
    (hB : 0 ≤ B) (hb : 0 < mass B) (h : OrderBand ((1-x)^2) ((1+x)^2) A B) :
    Close (16*x) ((mass B)⁻¹ • B) A := by
  have hl : (1-16*x) ≤ (1-x)^2/(1+x)^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg x, pow_nonneg hx 3]
  have hu : (1+x)^2/(1-x)^2 ≤ 1+16*x := by
    rw [div_le_iff₀ (pow_pos (by linarith) _)]
    nlinarith [mul_nonneg hx (show 0 ≤ (1-x)^2 - 1/4 by nlinarith)]
  have ha' : 0 < mass A := by rw [ha]; norm_num
  have hn := normalize_order hb ha'
    (a := ((1+x)^2)⁻¹) (b := ((1-x)^2)⁻¹)
  have hx' : 0 < (1-x)^2 := pow_pos (by linarith) _
  have hx'' : 0 < (1+x)^2 := by positivity
  have he : ((1+x)^2)⁻¹ • A ≤ B := by
    simpa only [smul_smul,inv_mul_cancel₀ hx''.ne',one_smul] using
      smul_le_smul_of_nonneg_left h.2 (inv_pos.mpr hx'').le
  have hf : B ≤ ((1-x)^2)⁻¹ • A := by
    simpa only [smul_smul,inv_mul_cancel₀ hx'.ne',one_smul] using
      smul_le_smul_of_nonneg_left h.1 (inv_pos.mpr hx').le
  have hp : 0 ≤ A := le_trans (smul_nonneg hx'.le hB) h.1
  have hh := hn he hf (inv_pos.mpr hx'') hp
  simp only [ha,inv_one,one_smul,inv_div_inv] at hh
  exact ⟨psd_iff.mpr ((smul_le_smul_of_nonneg_right hl hp).trans hh.1),
    psd_iff.mpr (hh.2.trans (smul_le_smul_of_nonneg_right hu hp))⟩

theorem frame_test {A B : Op ι} (ha : mass A = 1) {x : ℝ}
    (h : Close x B A) : TraceTests B A x := by
  intro T ht
  have hn : ‖Tᴴ*T‖ ≤ 4 := by
    apply (norm_mul_le _ _).trans
    rw [Matrix.l2_opNorm_conjTranspose]
    nlinarith [norm_nonneg T]
  have hh : HC ((4:ℝ)⁻¹ • (Tᴴ*T)) := by
    refine ⟨(isHermitian_conjTranspose_mul_self T).smul (by simp [IsSelfAdjoint]),?_⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    linarith
  have he := close_test h hh
  rw [mul_smul_comm,mass_smul,ha,mul_one,abs_mul,abs_of_pos (by norm_num : 0 < (4:ℝ)⁻¹)] at he
  have h1 : quad B T - quad A T = mass ((B-A) * (Tᴴ*T)) := by simp [quad,mass,sub_mul]
  rw [h1]
  linarith


end TwoD.B
