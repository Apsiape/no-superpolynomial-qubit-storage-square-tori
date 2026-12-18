import LaneA.Heat
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.A
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 145000


open Real

def entry (i j : ι) : Op ι →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X => X i j
    map_add' := by intros;rfl
    map_smul' := by intros;rfl
  }

theorem pos_mean {f : ℝ → Op ι} (hh : ∀ t, (f t).PosSemidef)
    (hi : ∀ i j, Integrable (fun t => f t i j)) :
    (Matrix.of fun i j => ∫ t, f t i j).PosSemidef := by
  have hm : Integrable f := by
    have he (t : ℝ) : f t = ∑ i, ∑ j, (f t i j) • single i j 1 := (matrix_sum_units _).symm
    rw [funext he]
    apply integrable_finsetSum
    intro i _
    exact integrable_finsetSum _ (fun j _ => (hi i j).smul_const (single i j (1:ℂ)))
  have he : (Matrix.of fun i j => ∫ t, f t i j) = ∫ t, f t := by
    ext i j
    exact (entry i j).integral_comp_comm hm
  rw [he]
  exact Matrix.nonneg_iff_posSemidef.mp (integral_nonneg (fun t => (hh t).nonneg))

def choiCurve (H : Op ι) (t : ℝ) : Op (ι × ι) :=
  Matrix.of fun i j => heat t • turn H t (single i.2 j.2 1) i.1 j.1

theorem turn_kraus {H : Op ι} (hh : H.IsHermitian) (X : Op ι) (t : ℝ) :
    turn H t X = ce H (Complex.I*t) * X * (ce H (Complex.I*t))ᴴ := by
  rw [turn_eq hh,move]
  congr 1
  unfold ce
  rw [← Matrix.exp_conjTranspose,conjTranspose_smul,hh.eq]
  simp

theorem choi_pos {H : Op ι} (hh : H.IsHermitian) (t : ℝ) :
    (choiCurve H t).PosSemidef := by
  let v := fun i : ι × ι => ce H (Complex.I*t) i.1 i.2
  have he : choiCurve H t = heat t • vecMulVec v (star v) := by
    ext i j
    simp [choiCurve,turn_kraus hh,Matrix.mul_apply,single_apply,ite_and,
      vecMulVec_apply,v,conjTranspose_apply]
  rw [he]
  exact (posSemidef_vecMulVec_self_star v).smul (heat_pos _).le

theorem heat_choi [Nonempty ι] {H : Op ι} (hh : H.IsHermitian) :
    (Matrix.of fun i j : ι × ι => smooth H (single i.2 j.2 1) i.1 j.1).PosSemidef := by
  have hi (i j : ι × ι) : Integrable (fun t => choiCurve H t i j) := by
    exact (entry i.1 j.1).integrable_comp (heat_turn_int hh (single i.2 j.2 1))
  have he : (Matrix.of fun i j : ι × ι => smooth H (single i.2 j.2 1) i.1 j.1) =
      (radius (1/2))⁻¹ • (Matrix.of fun i j => ∫ t, choiCurve H t i j) := by
    ext i j
    exact through_heat hh (entry i.1 j.1) (single i.2 j.2 1)
  rw [he]
  exact (pos_mean (choi_pos hh) hi).smul
    (inv_pos.mpr (radius_pos (by norm_num : (0:ℝ)<1/2))).le

theorem heat_mean_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E) : (radius (1/2))⁻¹ • (∫ t, heat t • A) = A := by
  rw [integral_smul_const,heat_total,inv_smul_smul₀ (radius_pos (by norm_num : (0:ℝ)<1/2)).ne']

theorem heat_channel [Nonempty ι] {H : Op ι} (hh : H.IsHermitian) :
    ∃ E : Channel ι ι, E.act = smooth H := by
  apply of_choi (heatMap hh) (heat_choi hh)
  intro X
  let L := (Matrix.traceLinearMap ι ℂ ℂ).toContinuousLinearMap
  have he (t : ℝ) : L (turn H t X) = trace X := (congrArg trace (turn_eq hh t X)).trans
    (move_trace ..)
  change L (smooth H X) = trace X
  rw [through_heat hh]
  simp only [he,heat_mean_const]

theorem heat_stationary {H : Op ι} (hh : H.IsHermitian) (β : ℝ) :
    smooth H (G β H * G β H) = G β H * G β H := by
  simp only [smooth_eq,turn_eq hh,move_mul,move_G,heat_mean_const]

theorem heat_sandwich [Nonempty ι] {H : Op ι} (hh : H.IsHermitian) (β : ℝ) (A : Op ι) :
    smooth H (G β H * A * G β H) = G β H * smooth H A * G β H := by
  let W := G β H
  let L : Op ι →L[ℂ] Op ι :=
    LinearMap.toContinuousLinearMap {
      toFun := fun X => W*X*W
      map_add' := by intros;simp only [mul_add,add_mul]
      map_smul' := by intros;simp only [mul_smul_comm,smul_mul_assoc,RingHom.id_apply] }
  change smooth H (W*A*W) = L (smooth H A)
  rw [through_heat hh,smooth_eq]
  simp only [turn_eq hh,move_mul,W,move_G]
  rfl

theorem heat_write [Nonempty ι] {H : Op ι} (hh : H.IsHermitian) (β : ℝ)
    (E : Channel Bit ι) (he : thermal (gibbs β H) E) :
    ∃ Q : Channel Bit ι, thermal (gibbs β H) Q ∧ ∀ i,
      coeff (G β H) (seed Q i) = smooth H (coeff (G β H) (seed E i)) := by
  obtain ⟨R,hR⟩ := heat_channel hh
  obtain ⟨Q,hQ⟩ := channel_comp E R
  rw [hR] at hQ
  refine ⟨Q,?_,fun i => ?_⟩
  · rw [thermal,hQ,Function.comp_apply,show E.act _ = _ from he,← G_sq hh,heat_stationary hh]
  have hw := G_pd hh β
  have hu := hw.isUnit
  apply hu.mul_left_inj.mp
  apply hu.mul_right_inj.mp
  rw [← mul_assoc,← mul_assoc,coeff_cancel hw,← heat_sandwich hh,coeff_cancel hw]
  rw [seed,seed,hQ]
  rfl

end TwoD.A

