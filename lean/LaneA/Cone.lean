import LaneA.Kraus
import LaneA.Flow
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.MetricSpace.HausdorffDistance
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.A
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open Metric

/-- The distance to a closed set stays zero when each nearest point admits a
tangent curve and the difference of velocities has a uniform linear bound.
The derivative is needed only in the interior of a regular piece. -/
theorem invariant {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {s : Set E} (hc : IsClosed s) {a b : ℝ} (hab : a ≤ b) (bad : Finset ℝ)
    (f : ℝ → E) (hf : ContinuousOn f (Icc a b)) (C : ℝ)
    (hd : ∀ t ∈ Ioo a b, t ∉ bad → ∀ y ∈ s, ∃ g : ℝ → E, g t = y ∧
      (∀ z > t, g z ∈ s) ∧ ∃ v, HasDerivAt (fun z => f z - g z) v t ∧ ‖v‖ ≤ C * ‖f t - y‖)
    (ha : f a ∈ s) : f b ∈ s := by
  have hs : s.Nonempty := ⟨_,ha⟩
  let d := fun t => infDist (f t) s
  have hcont : ContinuousOn d (Icc a b) := (continuous_infDist_pt s).comp_continuousOn hf
  refine pieces bad (fun x y => f x ∈ s → f y ∈ s)
    (fun _ _ _ _ _ h k => k ∘ h) hab ?_ ha
  intro u w hu huw hw hreg h0
  rcases huw.eq_or_lt with he|hlt
  · rwa [← he]
  have estimate (x : ℝ) (hx : x ∈ Ioo u w) : d w ≤ d x * Real.exp (C * (w-x)) := by
    rw [← gronwallBound_ε0]
    refine le_gronwallBound_of_liminf_deriv_right_le (f' := fun t => C * d t)
      (hcont.mono (Icc_subset_Icc (hu.trans hx.1.le) hw)) ?_ le_rfl
      (fun _ _ => (add_zero _).symm.le) w (right_mem_Icc.mpr hx.2.le)
    intro t ht r hr
    have ht' : t ∈ Ioo u w := ⟨hx.1.trans_le ht.1,ht.2⟩
    obtain ⟨y,hy,he⟩ := hc.exists_infDist_eq_dist hs (f t)
    rw [dist_eq_norm] at he
    obtain ⟨g,hg,hpos,v,hv,hb⟩ :=
      hd t ⟨hu.trans_lt ht'.1,ht.2.trans_le hw⟩ (hreg t ht') y hy
    change C * infDist (f t) s < r at hr
    rw [he] at hr
    have hsl := hv.hasDerivWithinAt.liminf_right_slope_norm_le (hb.trans_lt hr)
    refine hsl.mp (Eventually.mono self_mem_nhdsWithin fun z hz hlt' => ?_)
    rw [hg] at hlt'
    have hle : d z ≤ ‖f z - g z‖ := by
      rw [← dist_eq_norm]
      exact infDist_le_dist_of_mem (hpos z hz)
    have ht0 : d t = ‖f t - y‖ := he
    rw [ht0]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_sub hle le_rfl)
      (inv_nonneg.mpr (sub_nonneg.mpr (le_of_lt hz)))) hlt'
  have hcl : u ∈ closure (Ioo u w) := by
    rw [closure_Ioo hlt.ne]
    exact left_mem_Icc.mpr hlt.le
  have hc' : ContinuousWithinAt d (Ioo u w) u :=
    (hcont u ⟨hu,hlt.le.trans hw⟩).mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc hu hw))
  have hu' : ContinuousWithinAt (fun x => d x * Real.exp (C * (w-x))) (Ioo u w) u := by
    apply hc'.mul; fun_prop
  have hi := continuousWithinAt_const.closure_le hcl hu' estimate
  have hz : d u = 0 := infDist_zero_of_mem h0
  rw [hz,zero_mul] at hi
  exact (hc.mem_iff_infDist_zero hs).mpr (le_antisymm hi infDist_nonneg)

/-- An amplified state equation written in blocks. -/
def dualBlocks (L : Op ι → Op ι) (X Y : Op (ι × κ)) : Prop :=
  ∀ a b Z, trace (block Y a b * Z) = trace (block X a b * L Z)

def blockMap (i j : κ) : Op (ι × κ) →L[ℂ] Op ι := LinearMap.toContinuousLinearMap
  { toFun := fun X => block X i j
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

/-- No uniformity in dimension is needed to propagate positivity. -/
theorem dual_bound (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (B : ℝ) : ∃ C : ℝ, ∀ (L : Op ι → Op ι), (∀ Z, ‖L Z‖ ≤ B * ‖Z‖) →
    ∀ (X Y : Op (ι × κ)), dualBlocks L X Y → ‖Y‖ ≤ C * ‖X‖ := by
  let W (i j : ι × κ) : Op (ι × κ) := single i j 1
  let E (i j : ι × κ) : Op ι := single j.1 i.1 1
  let D (i j : ι × κ) :=
    ‖vecHS (ι := ι)‖ * ‖blockMap (ι := ι) i.2 j.2‖ *
      (‖vecHS (ι := ι)‖ * (|B| * ‖E i j‖))
  refine ⟨∑ i, ∑ j, D i j * ‖W i j‖, fun L hL X Y h => ?_⟩
  have hh (i j : ι × κ) : ‖Y i j‖ ≤ D i j * ‖X‖ := by
    have he : Y i j = trace (block X i.2 j.2 * L (E i j)) := by
      rw [← h]
      simp [E,trace_mul_single,block]
    rw [he]
    have hcs := trace_cs (block X i.2 j.2)ᴴ (L (E i j))
    rw [conjTranspose_conjTranspose,hs_adj,← vecHS_norm,← vecHS_norm] at hcs
    refine hcs.trans ?_
    change ‖vecHS (blockMap i.2 j.2 X)‖ * _ ≤ _
    calc
      _ ≤ (‖vecHS (ι := ι)‖ * (‖blockMap (ι := ι) i.2 j.2‖ * ‖X‖)) *
          (‖vecHS (ι := ι)‖ * (|B| * ‖E i j‖)) := by
        apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
        · exact (vecHS.le_opNorm (blockMap i.2 j.2 X)).trans (mul_le_mul_of_nonneg_left
            ((blockMap i.2 j.2).le_opNorm X) (norm_nonneg _))
        · exact (vecHS.le_opNorm (L (E i j))).trans (mul_le_mul_of_nonneg_left
            ((hL (E i j)).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (norm_nonneg (E i j)))) (norm_nonneg _))
      _ = _ := by unfold D; ring
  have hy : Y = ∑ i, ∑ j, Y i j • W i j := by
    ext; simp [W, Matrix.sum_apply,single_apply,ite_and]
  conv_lhs => rw [hy]
  simp only [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [norm_smul, mul_right_comm (D i j)]
  exact mul_le_mul_of_nonneg_right (hh _ _) (norm_nonneg _)

theorem block_left (J : Op ι) (X : Op (ι × κ)) (a b : κ) :
    block ((J ⊗ₖ (1 : Op κ)) * X) a b = J * block X a b := by
  ext i j
  simp [block,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]

theorem block_right (J : Op ι) (X : Op (ι × κ)) (a b : κ) :
    block (X * (J ⊗ₖ (1 : Op κ))) a b = block X a b * J := by
  ext i j
  simp [block,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]

theorem block_sum_aux {τ : Type} [Fintype τ] (f : τ → Op (ι × κ)) (a b : κ) :
    block (∑ i, f i) a b = ∑ i, block (f i) a b :=
  map_sum (blockMap a b) _ _

theorem markov_split {L : Op ι → Op ι} (h : Markov L) :
    ∃ (K : Op ι) (n : ℕ) (J : Fin n → Op ι),
      ∀ X, L X = Kᴴ * X + X * K + ∑ j, (J j)ᴴ * X * J j := by
  obtain ⟨H,hH,n,J,hL⟩ := h
  refine ⟨(-Complex.I) • H - (2:ℂ)⁻¹ • ∑ j, (J j)ᴴ * J j, n, J, fun X => ?_⟩
  rw [hL]
  simp only [conjTranspose_sub,conjTranspose_smul,map_neg,Complex.star_def,
    Complex.conj_I, neg_neg, map_inv₀, map_ofNat, conjTranspose_sum,conjTranspose_mul,
    conjTranspose_conjTranspose,hH.eq,dissipator,bracket,smul_sub,Finset.sum_sub_distrib,
    Matrix.sum_mul,Matrix.mul_sum,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,
    ← Finset.smul_sum, Finset.sum_add_distrib, smul_add]
  simp only [neg_smul]
  abel

theorem markov_unital {L : Op ι → Op ι} (h : Markov L) : L 1 = 0 := by
  obtain ⟨H,_,n,J,hL⟩ := h
  have he (A : Op ι) : (2:ℂ)⁻¹ • (A+A) = A := by
    rw [← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  simp [hL,bracket,dissipator,he]


theorem tangent_step {L : Op ι → Op ι} (h : Markov L)
    {X : Op (ι × κ)} (hx : X.PosSemidef) :
    ∃ Y Z : Op (ι × κ), dualBlocks L X Y ∧
      ∀ r : ℝ, 0 ≤ r → (X + r • Y + r^2 • Z).PosSemidef := by
  obtain ⟨K,n,J,hL⟩ := markov_split h
  let A := K ⊗ₖ (1 : Op κ)
  let V (i : Fin n) := J i ⊗ₖ (1 : Op κ)
  let G := ∑ i, V i * X * (V i)ᴴ
  refine ⟨A * X + X * Aᴴ + G,A * X * Aᴴ,?_,?_⟩
  · intro a b Z
    have ha (U W : Op (ι × κ)) : block (U+W) a b = block U a b + block W a b := rfl
    simp only [ha,hL,A,G,V,block_sum_aux,conjTranspose_kronecker,conjTranspose_one,
      block_right,block_left,mul_add,add_mul,Matrix.mul_sum,Matrix.sum_mul,trace_add,trace_sum]
    have h1 := trace_mul_cycle K (block X a b) Z
    have h2 (j : Fin n) : trace (J j * block X a b * (J j)ᴴ * Z) =
        trace (block X a b * ((J j)ᴴ * Z * J j)) := by
      simp only [mul_assoc]
      rw [trace_mul_comm (J j)]
      simp only [mul_assoc]
    simp only [h2]
    simp only [mul_assoc]
    rw [trace_mul_comm K]
    simp only [mul_assoc,add_comm]
  · intro r hr
    have hg : G.PosSemidef := nonneg_iff_posSemidef.mp (Finset.sum_nonneg
      fun i _ => (hx.mul_mul_conjTranspose_same (V i)).nonneg)
    have hs := (hx.mul_mul_conjTranspose_same (1 + r • A)).add (hg.smul hr)
    convert hs using 1
    rw [pow_two]
    simp only [conjTranspose_add,conjTranspose_one,conjTranspose_smul,star_trivial, add_mul,
      mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,smul_smul,smul_add]
    abel


theorem cone_invariance (L : Path ι) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (mb : ∃ B : ℝ, ∀ t ≥ 0, ∀ X, ‖L t X‖ ≤ B * ‖X‖) (hm : ∀ t ≥ 0, Markov (L t))
    (f : ℝ → Op (ι × κ)) (bad : Finset ℝ) (hc : ContinuousOn f (Icc u v))
    (hd : ∀ t ∈ Ioo u v, t ∉ bad → ∃ V, HasDerivAt f V t ∧ dualBlocks (L t) (f t) V)
    (ha : (f u).PosSemidef) : (f v).PosSemidef := by
  obtain ⟨B,hB⟩ := mb
  obtain ⟨C,hC⟩ := dual_bound ι κ B
  let : ProperSpace (Op (ι × κ)) := FiniteDimensional.proper ℝ _
  refine invariant (s := {X : Op (ι × κ) | X.PosSemidef}) (Matrix.posSemidef_is_closed (n := ι × κ) (𝕜 := ℂ)) huv bad f hc C ?_ ha
  intro t ht hreg X hx
  have ht0 := hu.trans ht.1.le
  obtain ⟨V,hV,hf⟩ := hd t ht hreg
  obtain ⟨Y,Z,hY,hp⟩ := tangent_step (hm t ht0) hx
  let g (z : ℝ) := X + (z-t) • Y + (z-t)^2 • Z
  have hg : HasDerivAt g Y t := by
    have h1 := (hasDerivAt_id' t).sub_const t
    have hh := ((h1.smul_const Y).const_add X).fun_add ((h1.pow 2).smul_const Z)
    simpa [g] using hh
  refine ⟨g, by simp [g],fun z hz => hp _ (sub_nonneg.mpr hz.le),V-Y,hV.fun_sub hg,?_⟩
  apply hC (L t) (hB t ht0)
  intro a b Z
  have hs (D E : Op (ι × κ)) : block (D-E) a b = block D a b - block E a b := rfl
  simp only [hs,sub_mul,trace_sub,hf a b Z,hY a b Z]

end TwoD.A
