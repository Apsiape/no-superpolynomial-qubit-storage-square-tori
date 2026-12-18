import LaneB.SmoothedColumn
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

def relativeC (A B : Op ι) : Op ι →L[ℂ] Op ι :=
  ((ContinuousLinearMap.mul ℂ (Op ι)).flip B).comp (ContinuousLinearMap.mul ℂ (Op ι) A⁻¹)

theorem relativeC_eq (A B X : Op ι) : relativeC A B X = A⁻¹ * X * B := rfl

theorem relative_loop {A B : Op ι} (ha : A.IsHermitian) {P U X Y : Op (ι × κ)}
    (hp : P = X * U * Y⁻¹) (t : ℝ) :
    let G := liftR κ (boltz (1/2) A)
    relativeC (G*X) (G*Y) (dressedLoop A B P t) =
      similarity X (liftR κ (echo A B t)) * U * similarity Y (liftR κ (echo B A t)) := by
  intro G
  have hg : IsUnit G := lift_unit (boltz_pd ha _).isUnit
  rw [relativeC_eq,dressedLoop,echoZ_real,echoZ_real,lift_inv,Matrix.mul_inv_rev,hp,
    similarity_apply,similarity_apply]
  change X⁻¹ * G⁻¹ * (G * _ * _ * (_ * G⁻¹)) * (G * Y) = _
  simp only [mul_assoc]
  rw [← mul_assoc G⁻¹ G,inv_l hg,one_mul,← mul_assoc G⁻¹ G,inv_l hg,one_mul]

theorem relative_long {F G U : Op ι} (hu : U ∈ unitary (Op ι)) {M v : ℝ}
    (hv : 0 ≤ v) (h : ‖F‖ * ‖G‖ ≤ M * Real.exp v) :
    ‖F*U*G-U‖ ≤ (M+1) * Real.exp v := by
  apply (norm_sub_le _ _).trans
  rw [add_mul,one_mul]
  apply add_le_add _ ((unitary_bound hu).trans (Real.one_le_exp hv))
  apply (norm_mul_le _ _).trans
  exact (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (unitary_bound hu))) (norm_nonneg _)).trans h

def shortErr (e b : ℝ) := e*(1+e)+e+2*e+2*b

theorem loop_distance {A B : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian)
    {P U X Y V : Op (ι × κ)} (hp : P = X*U*Y⁻¹) (hu : U ∈ unitary (Op (ι × κ)))
    {e b M v R q : ℝ} (he : 0 ≤ e) (hb' : ‖U-V‖ ≤ b)
    (hm : 0 ≤ M) (hv : 0 ≤ v) (hq : 0 ≤ q)
    (hs : ∀ t : ℝ, |t| ≤ R →
      ‖distortion X (liftR κ (echo A B t))‖ ≤ e ∧
      ‖distortion Y (liftR κ (echo B A t))‖ ≤ e ∧
      ∃ Z ∈ unitary (Op ι), ‖echo A B t-Z‖ ≤ e ∧ Commute (liftR κ Z) V)
    (hl : ∀ t : ℝ, R ≤ |t| →
      ‖similarity X (liftR κ (echo A B t))‖ * ‖similarity Y (liftR κ (echo B A t))‖ ≤
        M * Real.exp (v*|t|)) :
    let G := liftR κ (boltz (1/2) A)
    ‖(G*X)⁻¹ * smoothRec A B P * (G*Y) - U‖ ≤ smearError 0 (shortErr e b) (M+1) v q R := by
  intro G
  have hn := (norm_nonneg _).trans hb'
  apply smear_bound (by norm_num) (by unfold shortErr; positivity) (by positivity)
    hq (relativeC (G*X) (G*Y)) (loop_integrable ha hb P)
  · intro t ht
    obtain ⟨h1,h2,Z,hZ,h3,h4⟩ := hs t ht
    dsimp only [G]
    rw [relative_loop ha hp]
    rw [distortion_apply] at h1 h2
    rw [← echo_adj ha hb, lift_adj] at h2 ⊢
    apply (relative_short (Q := liftR κ (echo A B t)) (A := liftR κ Z) he hu (lift_unitary (echo_unitary ha hb t)) (lift_unitary hZ)
      h4 h1 h2).trans
    rw [← lift_sub,shortErr]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((lift_norm _).trans h3) (by norm_num))) (mul_le_mul_of_nonneg_left hb' (by norm_num))
  · intro t ht
    dsimp only [G]
    rw [relative_loop ha hp]
    exact relative_long hu (by positivity) (hl t ht)

end TwoD.B
