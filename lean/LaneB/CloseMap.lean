import LaneB.ColumnChannel
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


theorem close_trans {A B D : Op ι} {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hd : 0 ≤ D) (h1 : Close a A B) (h2 : Close b B D) :
    Close (a+b+a*b) A D := by
  simp only [Close,psd_iff] at *
  have h3 := (smul_le_smul_of_nonneg_left h2.1 (sub_nonneg.mpr ha')).trans h1.1
  have h4 := h1.2.trans (smul_le_smul_of_nonneg_left h2.2 (show 0 ≤ 1+a by linarith))
  rw [smul_smul] at h3 h4
  exact ⟨(smul_le_smul_of_nonneg_right (by nlinarith [mul_nonneg ha hb]) hd).trans h3,
    h4.trans_eq (by congr 1; ring)⟩

theorem close_amp (V : Op ι) {A B : Op ι} {a : ℝ} (h : Close a A B) :
    Close a (amp V A) (amp V B) := by
  simp only [Close,psd_iff] at *
  simpa only [amp,Matrix.mul_smul,Matrix.smul_mul] using And.intro (amp_mono V h.1) (amp_mono V h.2)

theorem close_lift {A B : Op ι} {a : ℝ} (h : Close a A B) :
    Close a (liftR κ A) (liftR κ B) := by
  have he (r : ℝ) : liftR κ (r • B) = r • liftR κ B :=
    map_smul ((liftC κ).restrictScalars ℝ) _ _
  simp only [Close,psd_iff] at *
  simpa only [he] using And.intro (lift_mono (κ := κ) h.1) (lift_mono (κ := κ) h.2)

theorem correction_close {T D : Op ι} (hd : IsUnit D) {a : ℝ}
    (h : ‖similarity D T‖ ≤ a) (ha : a < 1) :
    Close (3*a) (amp (1+T) (zGram D)) (zGram D) := by
  have he : ‖D⁻¹ * ((1+T)*D) - 1‖ ≤ a := by
    rw [add_mul,one_mul,mul_add,inv_l hd,add_sub_cancel_left,← mul_assoc]
    exact h
  have hh := relative_unit_close hd (Submonoid.one_mem _) he ha
  simp only [amp,zGram,conjTranspose_mul,mul_assoc] at hh ⊢
  exact hh

theorem channel_corrected {X : Op (ι × κ)} {D T : Op ι} (hd : IsUnit D)
    {Y : Op (ι × κ)} (hy : 0 ≤ Y) {a b : ℝ} (hb : 0 ≤ b)
    (h0 : (1+T)ᴴ * trOut (Xᴴ*X) * (1+T) = 1)
    (h : ‖similarity D T‖ ≤ a) (ha : 3*a ≤ 1)
    (h1 : Close b (amp X (liftR κ (zGram D))) Y) :
    ∃ R : Channel ι (ι × κ), (∀ A, R.act A = amp X (liftR κ (amp (1+T) A))) ∧
      Close (3*a+b+3*a*b) (R.act (zGram D)) Y := by
  obtain ⟨R,hr⟩ := column_channel ((column_change X (1+T)).trans h0)
  have he (A : Op ι) : R.act A = amp X (liftR κ (amp (1+T) A)) := by
    rw [hr,amp_mul,lift_amp]
  refine ⟨R,he,?_⟩
  rw [he]
  have hn := (norm_nonneg _).trans h
  exact close_trans (by positivity) ha hb hy
    (close_amp X (close_lift (correction_close hd h (by linarith)))) h1


end TwoD.B
