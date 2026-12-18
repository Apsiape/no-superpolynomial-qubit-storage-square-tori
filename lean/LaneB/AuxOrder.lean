import LaneB.AuxColumn
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {τ : Type} [Fintype τ] [DecidableEq τ]

def outerLink (τ : Type) [Fintype τ] [DecidableEq τ] (G Y : Op ι) (W : Op (ι × κ)) :=
  surround τ (linkRec G Y W)

theorem outer_prior {L : Op ((τ × ι) × κ)} (hl : IsUnit L)
    (W : Op (ι × κ)) (G Y : Op ι) (h : Commute L (outerLink τ G Y W)) :
    surround τ (priorRec G Y W) = surround τ W*L * outerLink τ G Y W *
      (liftR κ (external τ Y) * L)⁻¹ := by
  rw [priorRec,surround_mul,surround_mul,surround_lift,external_inv]
  rw [Matrix.mul_inv_rev,← lift_inv,mul_assoc _ L,h.eq,← mul_assoc,← mul_assoc,
    mul_assoc (surround τ W * _),inv_r hl,mul_one]
  simp only [outerLink,mul_assoc]

def ExternalNear (A B : Op ι) (Y : Op ι) (W : Op (ι × κ))
    (L : Op ((τ × ι) × κ)) (V : Op (ι × κ)) (R e : ℝ) :=
  ∀ t : ℝ, |t| ≤ R →
    ‖distortion (surround τ W*L) (liftR κ (external τ (echo A B t)))‖ ≤ e ∧
    ‖distortion (liftR κ (external τ Y)*L) (liftR κ (external τ (echo B A t)))‖ ≤ e ∧
    ∃ Z ∈ unitary (Op ι), ‖echo A B t-Z‖ ≤ e ∧ Commute (liftR κ Z) V

def ExternalFar (A B : Op ι) (Y : Op ι) (W : Op (ι × κ))
    (L : Op ((τ × ι) × κ)) (R M v : ℝ) :=
  ∀ t : ℝ, R ≤ |t| →
    ‖similarity (surround τ W*L) (liftR κ (external τ (echo A B t)))‖ *
    ‖similarity (liftR κ (external τ Y)*L) (liftR κ (external τ (echo B A t)))‖ ≤ M*Real.exp (v*|t|)

set_option maxHeartbeats 600000 in
theorem outer_weight {A B Y : Op ι} {W V : Op (ι × κ)} {L : Op ((τ × ι) × κ)}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (hy : IsUnit Y) (hw : IsUnit W) (hl : IsUnit L)
    (hc : Commute L (outerLink τ (boltz (1/2) B) Y W))
    {e b M v R q : ℝ} (he : 0 ≤ e)
    (hb' : ‖linkRec (boltz (1/2) B) Y W - V‖ ≤ b)
    (hm : 0 ≤ M) (hv : 0 ≤ v) (hq : 0 ≤ q)
    (hs : ExternalNear A B Y W L V R e) (ht : ExternalFar A B Y W L R M v)
    (hd : smearError 0 (shortErr e b) (M+1) v q R < 1) :
    let G := liftR κ (external τ (boltz (1/2) A))
    let C := smoothRec A B (priorRec (boltz (1/2) B) Y W)
    let δ := smearError 0 (shortErr e b) (M+1) v q R
    Close (3*δ) (amp (surround τ C) (zGram (G*(liftR κ (external τ Y) * L))))
      (zGram (G*(surround τ W*L))) := by
  intro G C δ
  have hu := surround_unitary (τ := τ) (link_unit (boltz_pd hb (1/2)).isUnit hy hw)
  have hclose : ‖outerLink τ (boltz (1/2) B) Y W - surround τ V‖ ≤ b := by
    rw [outerLink,← map_sub]
    exact (surround_norm _).trans hb'
  have h := loop_distance (external_herm ha) (external_herm hb)
    (outer_prior hl W _ Y hc) hu he hclose hm hv hq (by
      intro t ht
      rw [← external_echo,← external_echo]
      obtain ⟨h1,h2,Z,hz,h3,h4⟩ := hs t ht
      refine ⟨h1,h2,_,external_unitary hz,?_,?_⟩
      · rw [← map_sub]; exact (external_norm _).trans h3
      · rw [← surround_lift]
        show _ * _ = _ * _
        rw [← surround_mul,← surround_mul,h4.eq]) (by
      intro t h'
      rw [← external_echo,← external_echo]
      exact ht t h')
  dsimp only at h
  rw [← surround_smooth ha hb,← external_boltz] at h
  have hi : IsUnit (G * (surround τ W*L)) :=
    (lift_unit (external_unit (boltz_pd ha _).isUnit)).mul ((surround_unit hw).mul hl)
  have he' := relative_unit_close (X := surround τ C * (G*(liftR κ (external τ Y) * L))) hi hu
    (by rw [← mul_assoc]; exact h) hd
  rw [amp,zGram,zGram]
  rw [conjTranspose_mul] at he'
  simp only [mul_assoc] at he' ⊢
  exact he'


end TwoD.B
