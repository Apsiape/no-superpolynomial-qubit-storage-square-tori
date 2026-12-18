import LaneB.BandFree
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {L h r k : ℕ} {e : Sites (Torus L)} {Z : Finset (Torus L)}
  {v : TwoD.J.Visible} {a : Axes (Torus L)} {m : BandModel e Z v}
  {H : ℝ} {o : Torus L}

abbrev ExtendedOp (e : Sites (Torus L)) (v : TwoD.J.Visible) :=
  Op ((Fin v.j × Config e) × Fin v.y)

def fullWeight (m : BandModel e Z v) (D : VisibleOp v) : ExtendedOp e v :=
  fitMatrix (Equiv.refl _) (wholeSpace m).symm (Equiv.refl _) (thicken (Piece e Zᶜ) D)

theorem full_fit (m : BandModel e Z v) (X : ExtendedOp e v)
    (D : VisibleOp v) (he : fitMatrix (Equiv.refl _) (wholeSpace m) (Equiv.refl _) X =
      thicken (Piece e Zᶜ) D) : X = fullWeight m D := by
  rw [fullWeight,← he]
  exact (fit_inverse (Equiv.refl _) (wholeSpace m) (Equiv.refl _) _).symm

theorem full_weight_mul (m : BandModel e Z v) (D E : VisibleOp v) :
    fullWeight m (D*E) = fullWeight m D * fullWeight m E := by
  unfold fullWeight
  rw [thicken_mul,fit_mul]

theorem full_weight_leg (m : BandModel e Z v) (T : Op (Fin v.z)) :
    fullWeight m (legZ v T) = bothSides (Fin v.j) (Fin v.y) (TwoD.J.onSheet m T) := by
  symm
  apply full_fit
  change fitMatrix _ _ _ (liftR (Fin v.y) (external (Fin v.j) (TwoD.J.onSheet m T))) = _
  rw [fit_leg,whole_sheet,leg_external,thicken_front,front_external]

theorem full_weight_adj (m : BandModel e Z v) (D : VisibleOp v) :
    fullWeight m Dᴴ = (fullWeight m D)ᴴ := by
  unfold fullWeight thicken
  rw [lift_adj]
  rfl

theorem full_weight_mono (m : BandModel e Z v) {D E : VisibleOp v} (h : D ≤ E) :
    fullWeight m D ≤ fullWeight m E := by
  have ht := lift_mono (κ := Piece e Zᶜ) h
  rw [Matrix.le_iff] at ht ⊢
  exact (ht.submatrix (weave (Fin v.j) (Fin v.z) (Fin v.y) (Piece e Zᶜ)).symm).submatrix
    (fitSpace (Equiv.refl _) (wholeSpace m).symm (Equiv.refl _))

theorem full_weight_smul (m : BandModel e Z v) (c : ℝ) (D : VisibleOp v) :
    fullWeight m (c • D) = c • fullWeight m D := by
  have he : liftR (Piece e Zᶜ) (c • D) = c • liftR (Piece e Zᶜ) D :=
    map_smul ((liftC _).restrictScalars ℝ) c D
  unfold fullWeight thicken
  rw [he]
  rfl

theorem weight_bound {D : VisibleOp v} (ht : jointTests a H m) (hd : fourChoices m D)
    {X : ExtendedOp e v} (hu : IsUnit X) (hg : X*Xᴴ = fullWeight m D)
    (x : Torus L) (j : ℕ) :
    Admissible (d := e) (bothSides (Fin v.j) (Fin v.y)) X
      (atSite a x j ∩ Z) (Real.exp (H*((j:ℝ)+1))) := by
  intro U hU hs
  have hz := supported_mono Finset.inter_subset_right hs
  have hr := read_unit m hz hU
  have hv : bandRead m U ∈ unitary (Op (Fin v.z)) := ⟨hr.2,hr.1⟩
  have hp := full_weight_mono m (psd_iff.mp (ht D hd x j (bandRead m U)
    (by rw [sheet_read m hz]; exact supported_mono Finset.inter_subset_left hs)))
  rw [full_weight_mul,full_weight_mul,full_weight_adj,full_weight_leg,sheet_read m hz,
    full_weight_smul,← hg] at hp
  rw [similarity_apply,mul_assoc]
  apply relative_norm hu (Real.exp_pos _).le
  rw [conjTranspose_mul,mul_assoc,← mul_assoc X Xᴴ,← mul_assoc]
  refine hp.trans (smul_le_smul_of_nonneg_right ?_ (posSemidef_self_mul_conjTranspose _).nonneg)
  gcongr
  exact mul_le_of_le_one_right (Real.exp_pos _).le (unitary_bound hv)


end TwoD.B
