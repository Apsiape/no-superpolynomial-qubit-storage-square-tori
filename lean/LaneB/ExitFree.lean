import LaneB.BandWindows
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
set_option linter.unusedSectionVars false
open TwoD.J
variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L h r k n : ℕ} {e : Sites (Torus L)} {a : Axes (Torus L)} {o : Torus L}
  {H : ℝ}

variable {Z : Finset (Torus L)} {v : TwoD.J.Visible} {m : BandModel e Z v}

theorem full_confined {D : VisibleOp v} {s : Finset (Torus L)}
    (hc : confined m D s) {X : Alg e} (hx : Supported e sᶜ X) :
    Commute (bothSides (Fin v.j) (Fin v.y) X) (fullWeight m D) := by
  refine commute_from_sites (visible_sides e _ _) ?_ hx
  intro x h i j
  have hp := unit_supported (d := e) x i j
  by_cases hz : x ∈ Z
  · have ht := supported_mono (Finset.singleton_subset_iff.mpr hz) hp
    have he := congrArg (fullWeight m) (hc (bandRead m (unitAt e x i j))
      (by rw [sheet_read m ht]; exact supported_mono (Finset.singleton_subset_iff.mpr h) hp)).eq
    rw [full_weight_mul,full_weight_mul,full_weight_leg,sheet_read m ht] at he
    exact he.symm
  · exact weight_outside m D (supported_mono
      (Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr hz)) hp)

theorem surround_inj (τ : Type) [Fintype τ] [DecidableEq τ] [Nonempty τ] :
    Function.Injective (surround τ (ι := ι) (κ := κ)) := by
  intro X Y h
  have ht := surround_back τ (X-Y)
  rw [map_sub,h,sub_self,norm_zero] at ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp ht)

theorem bandW_free (hf : BandForm a o h r k H m) {X : Alg e}
    (hx : Supported e (sideCollar a r k true)ᶜ X) :
    Commute (liftR (Fin v.y) X) (bandW m) := by
  let _ : Nonempty (Fin v.j) := ⟨⟨0,hf.inhabited.1⟩⟩
  have hw := (band_pd hf).2.1
  have hc := full_confined hf.right.2 hx
  rw [← padded_right hf,paddedRight,zGram,← surround_adj,← surround_mul] at hc
  have h : Commute (liftR (Fin v.y) X) (bandW m * (bandW m)ᴴ) := by
    apply surround_inj (Fin v.j)
    rw [surround_mul,surround_mul _ (liftR _ X),surround_lift]
    exact hc.eq
  have ht : Commute (CFC.sqrt (bandW m * (bandW m)ᴴ)) (liftR (Fin v.y) X) := h.symm.cfcₙ_nnreal NNReal.sqrt
  have hh : CFC.sqrt (bandW m * (bandW m)ᴴ) = bandW m := by
    rw [CFC.sqrt_eq_iff _ _ (posSemidef_self_mul_conjTranspose _).nonneg hw.posSemidef.nonneg,
      hw.isHermitian.eq]
  rw [hh] at ht
  exact ht.symm

theorem bandY_free (hf : BandForm a o h r k H m) {X : Alg e}
    (hx : Supported e (sideCollar a r k true)ᶜ X) : Commute X (bandY m) := by
  have h := bandW_free hf hx
  have ht : Commute (liftR (Fin v.y) X) (bandW m * (bandW m)ᴴ) := by
    rw [(band_pd hf).2.1.isHermitian.eq]
    exact h.mul_right h
  exact ((trace_commute ht).symm.cfcₙ_nnreal NNReal.sqrt).symm

theorem extend_comm {A B : Op ι} (h : Commute A B) :
    Commute (external τ A) (external τ B) := by
  show _ * _ = _ * _
  rw [← external_mul,← external_mul,h.eq]

theorem tack_comm {A B : Op ι} (h : Commute A B) :
    Commute (liftR κ A) (liftR κ B) := by
  show _ * _ = _ * _
  rw [← lift_mul,← lift_mul,h.eq]

theorem wrap_comm {A B : Op (ι × κ)} (h : Commute A B) :
    Commute (surround τ A) (surround τ B) := by
  show _ * _ = _ * _
  rw [← surround_mul,← surround_mul,h.eq]

theorem drop_commuting {D P X : Op ι} (hu : IsUnit D) (hc : Commute X D) :
    similarity (D*P) X = similarity P X := by
  rw [similarity_apply,Matrix.mul_inv_rev,mul_assoc,mul_assoc,← mul_assoc X,
    ← mul_assoc D⁻¹,← mul_assoc D⁻¹,← similarity_apply,similarity_fixed hu hc,similarity_apply,mul_assoc]

end TwoD.B

