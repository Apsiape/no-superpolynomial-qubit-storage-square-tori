import LaneD.Dynamics
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 160000

def slice (X : Op ι) := {Y : Op ι | Y.PosSemidef ∧ trace Y = trace X}

theorem compact_slice (X : Op ι) : IsCompact (slice X) := by
  let : ProperSpace (Op ι) := FiniteDimensional.proper ℝ _
  have ht : Continuous (fun Y : Op ι => trace Y) := by
    have h' : Continuous (fun Y : Op ι => trace (Y * 1)) := (traceAt (1 : Op ι)).continuous
    simpa only [mul_one] using h'
  have hc : IsClosed (slice X) := (Matrix.posSemidef_is_closed (n := ι) (𝕜 := ℂ)).inter
    (isClosed_eq ht continuous_const)
  let c := ‖TwoD.A.unvec (ι := ι)‖ * Real.sqrt (trace X).re
  refine (isCompact_closedBall (0 : Op ι) (c*c)).of_isClosed_subset hc ?_
  intro Y hy
  obtain ⟨Z,hZ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hy.1.nonneg
  rw [star_eq_conjTranspose] at hZ
  have hz : ‖Z‖ ≤ c := by
    have hh := TwoD.A.hs_op_aux Z
    rwa [hs,hsSq,← hZ,hy.2] at hh
  rw [Metric.mem_closedBall,dist_zero_right,hZ]
  exact (norm_mul_le _ _).trans (mul_le_mul (by rwa [Matrix.l2_opNorm_conjTranspose]) hz
    (norm_nonneg _) ((norm_nonneg _).trans hz))

theorem frozen_slice {M : Op ι → Op ι} {A : SuperC ι} (hm : Markov M) (ha : TraceDual M A)
    {X Y : Op (ι × κ)} (hY : Y ∈ slice X) (r : ℝ) (hr : 0 ≤ r) :
    TwoD.A.amplify (NormedSpace.exp (r • A) : SuperC ι) Y ∈ slice X := by
  have h := frozen_evolution hm ha
  have h0 : NormedSpace.exp ((0:ℝ) • A) = (1 : SuperC ι) := by
    rw [show (0:ℝ) • A = 0 from zero_smul ℝ A, NormedSpace.exp_zero]
  refine ⟨TwoD.A.amp_positive h (fun _ _ => hm) le_rfl hr Y (TwoD.A.block Y)
    (fun a b => by rw [h0]; rfl) hY.1, ?_⟩
  have ht (D : Op ι) : trace (NormedSpace.exp (r • A) D) = trace D := by
    have ht := TwoD.A.trace_preserved h (fun _ _ => hm) le_rfl hr D
    rw [h0] at ht
    exact ht
  have he (Z : Op (ι × κ)) : trace Z = ∑ j, trace (TwoD.A.block Z j j) := by
    simp only [trace,diag_apply,TwoD.A.block,of_apply,Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [← hY.2,he,he Y]
  exact Finset.sum_congr rfl fun j _ => ht (TwoD.A.block Y j j)

def probe (l : Op (ι × κ) →L[ℝ] ℝ) : Op (ι × κ) →L[ℝ] SuperC ι →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun (X : Op (ι × κ)) => LinearMap.toContinuousLinearMap
        { toFun := fun (Q : SuperC ι) => l (TwoD.A.amplify Q X)
          map_add' := by intro A B; exact map_add l (TwoD.A.amplify A X) (TwoD.A.amplify B X)
          map_smul' := by intro r A; exact map_smul l r (TwoD.A.amplify A X) }
      map_add' := by
        intro X Y
        ext1 Q
        have he : TwoD.A.amplify Q (X + Y) = TwoD.A.amplify Q X + TwoD.A.amplify Q Y := by
          ext i j
          exact congrArg (fun M : Op ι => M i.1 j.1) (map_add Q (TwoD.A.block X i.2 j.2) (TwoD.A.block Y i.2 j.2))
        exact (congrArg l he).trans (map_add l _ _)
      map_smul' := by
        intro r X
        ext1 Q
        have he : TwoD.A.amplify Q (r • X) = r • TwoD.A.amplify Q X := by
          ext i j
          exact congrArg (fun M : Op ι => M i.1 j.1)
            (map_smul (Q.restrictScalars ℝ) r (TwoD.A.block X i.2 j.2))
        exact (congrArg l he).trans (map_smul l _ _) }

theorem probe_comp (l : Op (ι × κ) →L[ℝ] ℝ) (Y : Op (ι × κ)) (Q R : SuperC ι) :
    probe l (TwoD.A.amplify R Y) Q = probe l Y (Q * R) := rfl

theorem probe_id (l : Op (ι × κ) →L[ℝ] ℝ) (Y : Op (ι × κ)) :
    probe l Y 1 = l Y := rfl

theorem probe_eval (l : Op (ι × κ) →L[ℝ] ℝ) (Y : Op (ι × κ)) (Q : SuperC ι) :
    probe l Y Q = l (TwoD.A.amplify Q Y) := rfl

set_option maxHeartbeats 380000 in
theorem complete_positive {L : Path ι} {P : Propagator ι} (h : Evolves L P)
    (hm : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), Markov (L t))
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (X : Op (ι × κ)) (hx : X.PosSemidef) :
    (TwoD.A.amplify (P v u) X).PosSemidef := by
  let S := {Y : Op (ι × κ) | Y.PosSemidef}
  have cv : Convex ℝ S := fun _ hy _ hz _ _ ha hb _ =>
    (Matrix.PosSemidef.smul hy ha).add (Matrix.PosSemidef.smul hz hb)
  by_contra hn
  obtain ⟨l,b,hb,hpos⟩ := geometric_hahn_banach_point_closed cv
    (Matrix.posSemidef_is_closed (n := ι × κ) (𝕜 := ℂ)) hn
  have hx' : X ∈ slice X := ⟨hx,rfl⟩
  have hmin : ∃ Y ∈ slice X, probe l Y 1 ≤ probe l X (P v u) := by
    refine transport_min (E := SuperC ι) (F := Op (ι × κ)) (P := P v)
      (compact_slice X) hx' (probe l) huv (h.backwardAC u v hu huv) (h.initial v (hu.trans huv)) ?_
    filter_upwards [h.backward u v hu huv, on_interval hu hm] with t ht hmt
    obtain ⟨A,hA,hder⟩ := ht
    exact ⟨A,hder,fun r hr Y hY => ⟨_,frozen_slice hmt hA hY r hr,fun Q => probe_comp l Y Q _⟩⟩
  obtain ⟨Y,hY,hle⟩ := hmin
  rw [probe_id,probe_eval] at hle
  exact (not_lt_of_ge hle) (hb.trans (hpos Y hY.1))

theorem channel {L : Path ι} {P : Propagator ι} (h : Evolves L P)
    (hm : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), Markov (L t))
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    ∃ R : Channel ι ι, R.act = ⇑(P v u) :=
  TwoD.A.kraus (P v u).toLinearMap (fun _ X => complete_positive h hm hu huv X)
    (trace_preserved h hm hu huv)

end TwoD.D
