import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import LaneB.Cover
import LaneB.FixedWeight
import LaneB.Bands
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


theorem amp_scalar (V : Op ι) (c : ℝ) (X : Op ι) :
    amp V (c • X) = c • amp V X := by simp only [amp,mul_smul_comm,smul_mul_assoc]

theorem weighted_amp_bound {D X : Op ι} (hd : IsUnit D) {c : ℝ} (h : ‖similarity D X‖ ≤ c) :
    amp X (D*Dᴴ) ≤ c^2 • (D*Dᴴ) := by
  have e : D * similarity D X = X*D := by rw [similarity_apply,← mul_assoc,← mul_assoc,inv_r hd,one_mul]
  have g := amp_mono D (co_gram_bound _ c h)
  rw [mul_smul_comm,smul_mul_assoc,mul_one,← mul_assoc,e,mul_assoc,← conjTranspose_mul,e] at g
  simpa only [amp,mul_assoc,conjTranspose_mul] using g

theorem two_way_unit {D U : Op ι} (hd : IsUnit D) (hu : U ∈ unitary (Op ι)) {c : ℝ}
    (h : ‖similarity D U‖ ≤ c) (k : ‖similarity D Uᴴ‖ ≤ c) :
    orderBox (D*Dᴴ) (c^2) (amp U (D*Dᴴ)) := by
  refine ⟨?_,weighted_amp_bound hd h⟩
  have g : amp U (amp Uᴴ (D*Dᴴ)) ≤ amp U (c^2 • (D*Dᴴ)) := amp_mono U (weighted_amp_bound hd k)
  rw [← amp_mul,show U*Uᴴ = 1 from hu.2,amp_scalar] at g
  simpa only [amp,one_mul,conjTranspose_one,mul_one] using g

theorem central_amp_bound {Y X : Op ι} (hy : 0 ≤ Y) (hc : Commute X Y)
    (_ha : Commute Xᴴ Y) : amp X Y ≤ ‖X‖^2 • Y := by
  have h : Commute X (CFC.sqrt Y) := (hc.symm.cfcₙ_nnreal NNReal.sqrt).symm
  have hg := amp_mono (CFC.sqrt Y) (co_gram_bound X _ le_rfl)
  have he : amp X Y = amp (CFC.sqrt Y) (X*Xᴴ) := by
    have e := congrArg Matrix.conjTranspose h.eq
    rw [conjTranspose_mul,conjTranspose_mul] at e
    have w : amp X Y = amp X (CFC.sqrt Y * (CFC.sqrt Y)ᴴ) := congrArg (amp X) (sqrt_gram Y hy).symm
    rw [w,amp,amp,← mul_assoc X,h.eq]
    simp only [mul_assoc,e]
  rw [he]
  simpa only [amp,mul_smul_comm,smul_mul_assoc,mul_one,sqrt_gram Y hy] using hg

theorem similarity_from_center {D X Y : Op ι} (hd : IsUnit D)
    {c : ℝ} (hc : 0 ≤ c) (hb : orderBox (D*Dᴴ) c Y) (hy : 0 ≤ Y)
    (h : Commute X Y) (ha : Commute Xᴴ Y) : ‖similarity D X‖ ≤ c*‖X‖ := by
  rw [similarity_apply,mul_assoc]
  apply relative_norm hd (by positivity)
  have k : amp X (D*Dᴴ) ≤ amp X (c • Y) := amp_mono X hb.1
  rw [amp_scalar] at k
  have hu := k.trans (smul_le_smul_of_nonneg_left ((central_amp_bound hy h ha).trans
    (smul_le_smul_of_nonneg_left hb.2 (sq_nonneg _))) hc)
  rw [smul_smul,smul_smul,show c*‖X‖^2*c = (c*‖X‖)^2 by ring] at hu
  simpa only [amp,conjTranspose_mul,mul_assoc] using hu

theorem centered_weight {π : Alg d →L[ℂ] Op ι} {D : Op ι} {s : Finset S} {c : ℝ}
    (hπ : Visible π) (hd : IsUnit D) (hs : Covered π D s c) :
    ∃ Y, orderBox (D*Dᴴ) (c^2) Y ∧ ∀ X, Supported d s X → Commute (π X) Y := by
  obtain ⟨F,h1,hm,ha,hu,hf⟩ := hs
  have he : 1 ∈ π '' F := ⟨1,h1,hπ.1⟩
  have hU : ∀ U ∈ π '' F, U ∈ unitary (Op ι) := by
    rintro _ ⟨U,hU,rfl⟩
    exact visible_unit hπ (hu U hU).1
  have hM : ∀ U ∈ π '' F, ∀ V ∈ π '' F, U*V ∈ π '' F := by
    rintro _ ⟨U,hU,rfl⟩ _ ⟨V,hV,rfl⟩
    exact ⟨_,hm U hU V hV,hπ.2.1 _ _⟩
  have hg : ∀ U ∈ π '' F, orderBox (D*Dᴴ) (c^2) (amp U (D*Dᴴ)) := by
    rintro _ ⟨U,hU,rfl⟩
    apply two_way_unit hd (visible_unit hπ (hu _ hU).1) (hu _ hU).2.2
    rw [← hπ.2.2.1]
    exact (hu _ (ha _ hU)).2.2
  obtain ⟨Y,hY,hc⟩ := fixed_weight he hU hM hg
  exact ⟨Y,hY,hf Y (fun U hU => hc _ ⟨U,hU,rfl⟩)⟩

theorem region_operator {π : Alg d →L[ℂ] Op ι} {D : Op ι} {s : Finset S} {c : ℝ}
    (hπ : Visible π) (hd : IsUnit D) (hc : 0 < c) (hs : Covered π D s c)
    {X : Alg d} (hx : Supported d s X) : ‖similarity D (π X)‖ ≤ c^2*‖X‖ := by
  obtain ⟨Y,hY,h⟩ := centered_weight hπ hd hs
  have hp : 0 ≤ Y := by
    have ht := smul_le_smul_of_nonneg_left ((posSemidef_self_mul_conjTranspose D).nonneg.trans hY.1)
      (show 0 ≤ (c^2)⁻¹ by positivity)
    simpa only [smul_zero,smul_smul,inv_mul_cancel₀ (by positivity : c^2 ≠ 0),one_smul] using ht
  apply (similarity_from_center hd (sq_nonneg c) hY hp (h _ hx) ?_).trans
  · exact mul_le_mul_of_nonneg_left (hπ.2.2.2 _) (sq_nonneg _)
  · rw [← hπ.2.2.1]
    exact h _ (supported_adjoint hx)


end TwoD.B
