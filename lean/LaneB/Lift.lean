import LaneB.ColumnOrbit
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

theorem lift_pow (A : Op ι) (n : ℕ) : liftR κ (A^n) = (liftR κ A)^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,lift_one]
  | succ n ih => rw [pow_succ,lift_mul,ih,pow_succ]

set_option maxHeartbeats 700000 in
theorem lift_exp (A : Op ι) :
    liftR κ (NormedSpace.exp A) = NormedSpace.exp (liftR κ A) := by
  have h := exp_map_series ((liftC (ι := ι) κ).restrictScalars ℝ) A
  change HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • liftR κ (A^n))
    (liftR κ (NormedSpace.exp A)) at h
  simp_rw [lift_pow] at h
  have he := NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (liftR κ A)
  rw [NormedSpace.expSeries_apply_eq'] at he
  exact h.unique he

theorem lift_boltz (A : Op ι) (x : ℝ) :
    liftR κ (boltz x A) = boltz x (liftR κ A) := by
  have he : liftR κ (-x • A) = -x • liftR κ A :=
    map_smul ((liftC κ).restrictScalars ℝ) (-x) A
  rw [boltz,lift_exp,he,boltz]

theorem lift_herm {A : Op ι} (h : A.IsHermitian) : (liftR κ A).IsHermitian := by
  rw [Matrix.IsHermitian,← lift_adj,h.eq]

theorem lift_wave (A : Op ι) (t : ℝ) : liftR κ (wave A t) = wave (liftR κ A) t := by
  have he (z : ℂ) : liftR κ (z • A) = z • liftR κ A := map_smul (liftC κ) z A
  rw [wave_eq,ce,lift_exp,he,wave_eq,ce]

theorem lift_echo (A B : Op ι) (t : ℝ) :
    liftR κ (echo A B t) = echo (liftR κ A) (liftR κ B) t := by
  rw [echo,lift_mul,lift_wave,lift_wave,echo]

def PolarTests (A B : Op ι) (Y : Op ι) (W : Op (ι × κ)) (c : ℝ) :=
  EchoBound A B Y c ∧ EchoBound B A Y c ∧
  EchoBound (liftR κ A) (liftR κ B) W c ∧ EchoBound (liftR κ B) (liftR κ A) W c

theorem polar_changes {A B Y : Op ι} {W : Op (ι × κ)}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (hy : IsUnit Y) (hw : IsUnit W)
    (hY : Y.IsHermitian) (hW : W.IsHermitian)
    (hp : trOut (Wᴴ*W) = Yᴴ*Y)
    {c : ℝ} (hc : 0 < c) (hc' : 2*diskCost*c ≤ 1) (ht : PolarTests A B Y W c) :
    let G := boltz (1/2) A
    let H := boltz (1/2) B
    let b := 192 * Real.sqrt (diskError c)
    column (shortRec G Y W - shortRec H Y W) ≤ b ∧
    ‖linkRec G Y W - linkRec H Y W‖ ≤ b := by
  intro G H b
  obtain ⟨h1,h2,h3,h4⟩ := ht
  have h5 := polar_compare ha hb hy hY hc hc' h1 h2
  have h6 := polar_compare (lift_herm ha) (lift_herm hb) hw hW hc hc' h3 h4
  have hg : IsUnit G := (boltz_pd ha _).isUnit
  have hh : IsUnit H := (boltz_pd hb _).isUnit
  have he : ‖zPolar (liftR κ G * W) - zPolar (liftR κ H * W)‖ +
      ‖zPolar (G*Y) - zPolar (H*Y)‖ ≤ b := by
    unfold G H b
    rw [lift_boltz,lift_boltz]
    exact (add_le_add h6 h5).trans_eq (by ring)
  exact ⟨(short_change hg hh hy hw hY hW hp).trans he,
    (link_compare (zPolar_unitary ((lift_unit hh).mul hw)) (zPolar_unitary (hg.mul hy))).trans he⟩

end TwoD.B
