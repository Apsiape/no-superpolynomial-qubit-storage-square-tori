import LaneB.OrderError
import LaneB.SmearError
import LaneB.Smoothed
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

theorem orbit_cont (A B : Op ι) (X : Op (ι × κ)) : Continuous (orbit A B X) := by
  have hc (K J : Op ι) : Continuous fun t => liftR κ (echo K J t) := by
    simp_rw [← echoZ_real]
    exact (lift_diff (echoZ_diff K J)).continuous.comp Complex.continuous_ofReal
  exact ((hc A B).mul continuous_const).mul (hc B A)

theorem orbit_norm {A B : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (X : Op (ι × κ)) (t : ℝ) : ‖orbit A B X t‖ ≤ ‖X‖ := by
  have h1 := unitary_bound (lift_unitary (κ := κ) (echo_unitary ha hb t))
  have h2 := unitary_bound (lift_unitary (κ := κ) (echo_unitary hb ha t))
  unfold orbit
  apply (norm_mul_le _ _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) h2).trans
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h1)

theorem orbit_column {A B : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian)
    {X Y : Op (ι × κ)} (hx : column X ≤ 1) {e b q R : ℝ}
    (he : 0 ≤ e) (hb' : column (X-Y) ≤ b) (hq : 0 ≤ q)
    (hs : ∀ t : ℝ, |t| ≤ R → ∃ U ∈ unitary (Op ι),
      ‖echo A B t - U‖ ≤ e ∧ Commute (liftR κ U) Y) :
    column (smearAt (1/2) (orbit A B X) - X) ≤ smearError (1/2) (2*e+2*b) 2 0 q R := by
  have hn : 0 ≤ b := le_trans (norm_nonneg _) hb'
  have hi := smear_int (by norm_num : |(1:ℝ)/2| ≤ 1/2) (orbit_cont A B X) (orbit_norm ha hb X)
  rw [column,map_sub]
  apply smear_bound (by norm_num) (by positivity) (by norm_num) hq stack hi
  · intro t ht
    obtain ⟨U,hu,he',hc⟩ := hs t ht
    rw [← map_sub,orbit,← echo_adj ha hb]
    apply (revolve_close (echo_unitary ha hb t) hu hx hc).trans
    gcongr
  · intro t _
    rw [zero_mul,Real.exp_zero,mul_one,← map_sub,orbit,← echo_adj ha hb,map_sub]
    apply (norm_sub_le _ _).trans
    have h1 := (revolve_contraction (echo_unitary ha hb t) X).trans hx
    exact (add_le_add h1 hx).trans (by norm_num)

theorem smooth_gram {A B Y : Op ι} {W : Op (ι × κ)}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (hy : IsUnit Y) (hw : IsUnit W)
    (hp : trOut (W*Wᴴ) = Y*Yᴴ) {Z : Op (ι × κ)} {e b q R : ℝ}
    (he : 0 ≤ e) (hb' : column (shortRec (boltz (1/2) B) Y W - Z) ≤ b) (hq : 0 ≤ q)
    (hs : ∀ t : ℝ, |t| ≤ R → ∃ U ∈ unitary (Op ι),
      ‖echo A B t - U‖ ≤ e ∧ Commute (liftR κ U) Z) :
    let C := smoothRec A B (priorRec (boltz (1/2) B) Y W)
    let δ := smearError (1/2) (2*e+2*b) 2 0 q R
    Close ((2+δ)*δ) (trOut (Cᴴ*C)) 1 := by
  have h1 := short_gram (boltz_pd hb (1/2)).isUnit hy hw hp
  have h2 := orbit_column ha hb (column_one _ h1) he hb' hq hs
  rw [← smooth_recovery ha hb hy hw] at h2
  exact close_gram h1 h2

end TwoD.B
