import LaneA.Storage
import LaneA.Stationary
import LaneA.Positive
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.A
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000


/-- The three qubit inputs are scaled before applying the write. -/
def seed (E : Channel Bit ι) (i : Axis) := E.act ((2:ℂ)⁻¹ • pauli i)

def coeff (W ρ : Op ι) := W⁻¹ * ρ * W⁻¹

theorem coeff_cancel {W : Op ι} (hw : W.PosDef) (ρ : Op ι) :
    W * coeff W ρ * W = ρ := by
  have hu := W.isUnit_iff_isUnit_det.mp hw.isUnit
  rw [coeff,← mul_assoc W, mul_nonsing_inv_cancel_left _ _ hu,nonsing_inv_mul_cancel_right _ _ hu]

theorem coeff_seed (W : Op ι) (hw : W.IsHermitian) (E : Channel Bit ι) (i : Axis) :
    coeff W (seed E i) = normWrite W E (pauli i) := by
  have h : seed E i = (2:ℂ)⁻¹ • E.act (pauli i) := map_smul (channelMap E) _ _
  rw [h,coeff,normWrite_eq W E hw,mul_smul_comm,smul_mul_assoc]

theorem coeff_ratio (W : Op ι) (hw : W.PosDef) (E : Channel Bit ι) (he : thermal (W*W) E) :
    ∃ X, Ratio W E X (fun i => coeff W (seed E i)) := by
  simp_rw [coeff_seed W hw.isHermitian]
  exact ⟨_, pauli_ratio W E hw he⟩

def atTime (W : Op ι) (T : Path ι) (E : Channel Bit ι) (t : ℝ) (i : Axis) :=
  coeff W (T t (seed E i))

theorem mid_write {L T : Path ι} (h : Evolution L T) (hm : ∀ t ≥ 0, Markov (L t))
    {W : Op ι} (hw : W.PosDef) (E : Channel Bit ι) (he : thermal (W*W) E)
    {u : ℝ} (hu : 0 ≤ u) (hs : T u (W*W) = W*W) :
    ∃ (Q : Channel Bit ι), ∃ X, Q.act = T u ∘ E.act ∧ thermal (W*W) Q ∧
      Ratio W Q X (atTime W T E u) := by
  obtain ⟨R,hR⟩ := forward_channel h hm hu
  obtain ⟨Q,hQ⟩ := channel_comp E R
  rw [← hR] at hQ
  have hq : thermal (W*W) Q := by
    unfold thermal at *
    rw [hQ,Function.comp_apply,he,hs]
  obtain ⟨X,hX⟩ := coeff_ratio W hw Q hq
  refine ⟨Q,X,hQ,hq,?_⟩
  simpa only [atTime,seed,hQ,Function.comp_apply] using! hX

theorem mid_reader {L T : Path ι} (h : Evolution L T) (hm : ∀ t ≥ 0, Markov (L t))
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (E Q : Channel Bit ι)
    (hQ : Q.act = T u ∘ E.act) (R : Channel ι Bit) :
    ∃ P : Channel ι Bit, score Q id P = score E (T v) R := by
  obtain ⟨V,hV⟩ := positive L T h hm u hu v huv
  obtain ⟨P,hP⟩ := channel_comp V R
  refine ⟨P,?_⟩
  rw [score,score,hQ,hP,hV]
  rfl

def potential (W ρ : Op ι) := (trace (ρ * coeff W ρ)).re

theorem potential_bound {W ρ : Op ι} (hw : W.PosDef) (hn : hs W = 1)
    (ha : HC (coeff W ρ)) : |potential W ρ| ≤ 1 := by
  let A := coeff W ρ
  have hi := hs_right W A
  rw [hn,one_mul] at hi
  have hj : hs (W*A) ≤ 1 := hi.trans ha.2
  have hc := trace_cs (W*A)ᴴ (W*A)
  rw [hs_adj,conjTranspose_conjTranspose,← mul_assoc,coeff_cancel hw] at hc
  exact ((Complex.abs_re_le_norm _).trans hc).trans
    (by simpa using mul_le_mul hj hj (hs_nn _) zero_le_one)

theorem continuous_trace : Continuous (trace : Op ι → ℂ) := by
  have h : Continuous (fun X : Op ι => trace (X * 1)) := (traceAt (1 : Op ι)).continuous
  simpa using h

theorem potential_cont (W : Op ι) : Continuous (potential W) := by
  unfold potential coeff
  exact Complex.continuous_re.comp (continuous_trace.comp (by fun_prop))

theorem potential_deriv {f : ℝ → Op ι} {t : ℝ} (W : Op ι) (L : Op ι → Op ι)
    (hd : ∀ X, HasDerivAt (fun u => trace (f u * X)) (trace (f t * L X)) t) :
    HasDerivAt (fun u => potential W (f u)) (2 * (trace (f t * L (coeff W (f t)))).re) t := by
  obtain ⟨V,hV,hv⟩ := trace_deriv_strong hd
  have ha := (hV.const_mul W⁻¹).mul_const W⁻¹
  have hb := real_deriv (trace_deriv (hV.fun_mul ha) 1)
  simp only [mul_one, trace_add,Complex.add_re] at hb
  have he : trace (f t * (W⁻¹ * V * W⁻¹)) = trace (V * (W⁻¹ * f t * W⁻¹)) := by
    simp only [← mul_assoc]
    rw [mul_assoc _ V,trace_mul_comm]
    simp only [mul_assoc]
  rw [he,← two_mul,hv] at hb
  exact hb


def budget (W : Op ι) (T : Path ι) (E : Channel Bit ι) (t : ℝ) :=
  ∑ i, potential W (T t (seed E i))

theorem budget_bound {W : Op ι} (hw : W.PosDef) (hn : hs W = 1)
    (T : Path ι) (E : Channel Bit ι) (t : ℝ) (ha : ∀ i, HC (atTime W T E t i)) :
    |budget W T E t| ≤ 3 := by
  rw [budget]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Axis, (1:ℝ) := Finset.sum_le_sum fun i _ => potential_bound hw hn (ha i)
    _ = 3 := by simp [Axis]

theorem budget_deriv {L T : Path ι} {W : Op ι} (hw : W.PosDef) (E : Channel Bit ι) (t : ℝ)
    (hd : ∀ ρ X, HasDerivAt (fun u => trace (T u ρ * X)) (trace (T t ρ * L t X)) t)
    (ha : ∀ i, HC (atTime W T E t i)) :
    HasDerivAt (budget W T E)
      (∑ i, 2 * (kms W (atTime W T E t i) (L t (atTime W T E t i))).re) t := by
  apply HasDerivAt.fun_sum
  intro i _
  rw [kms,(ha i).1.eq,atTime,coeff_cancel hw]
  exact potential_deriv W (L t) (hd _)

theorem good_time {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (bad : Finset ℝ)
    (f g : ℝ → ℝ) (hc : ContinuousOn f (Icc 0 t)) (hb : ∀ u ≥ 0, |f u| ≤ 3)
    (hd : ∀ u ∈ Ioo 0 t, u ∉ bad → ∃ v, HasDerivAt f v u ∧ 2*r*g u ≤ -v) :
    ∃ u ∈ Ioo 0 t, u ∉ bad ∧ g u ≤ (4/r)/t := by
  by_contra! hn
  have h : -(f 0 + (8/t)*0) ≤ -(f t + (8/t)*t) := by
    apply mono_pieces (f := fun z => -(f z + (8/t)*z)) ht.le bad (by fun_prop)
    intro z hz hreg
    obtain ⟨v,hv,hg⟩ := hd z hz hreg
    refine ⟨_,(hv.fun_add ((hasDerivAt_id' z).const_mul (8/t))).neg,?_⟩
    have h1 := mul_lt_mul_of_pos_left (hn z hz hreg) (show 0 < 2*r by positivity)
    rw [show 2*r*(4/r/t) = 8/t by field_simp; ring] at h1
    rw [mul_one]
    linarith
  rw [div_mul_cancel₀ _ ht.ne'] at h
  linarith [(abs_le.mp (hb 0 le_rfl)).2,(abs_le.mp (hb t ht.le)).1]


/-- A thermal write and a reader at time zero with a small total reference form.
All evolution and channel assumptions are discharged here. -/
def LowForm (p : Floor) (β δ t : ℝ) (H : Alg d) : Prop :=
  ∃ (l : Letters d) (E : Channel Bit (Config d)) (R : Channel (Config d) Bit),
    Frame p.f₀ l ∧ thermal (gibbs β H) E ∧ 1/2+δ ≤ score E id R ∧
    ∑ i, D p.kind β H l (coeff (G β H) (seed E i)) ≤ (4/p.r₀)/t

theorem to_low_form {p : Floor} {β δ t : ℝ} {h : Interaction d}
    (ht : 0 < t) (hs : Success p β δ t (energy h)) : LowForm p β δ t (energy h) := by
  let _ := config_ne d
  obtain ⟨T,E,R,hc,he,hs⟩ := hs
  obtain ⟨l,L,hf,hl,hev⟩ := hc
  let W := G β (energy h)
  have hh := energy_hermitian h
  have hw := G_pd hh β
  have hm (u : ℝ) (hu : 0 ≤ u) : Markov (L u) := floor_markov hh (hl u hu)
  have hst (u : ℝ) (hu : 0 ≤ u) : T u (W*W) = W*W := by
    unfold W
    rw [G_sq hh]
    exact stationary p β h T ⟨l,L,hf,hl,hev⟩ u hu
  have he' : thermal (W*W) E := by unfold W; rwa [G_sq hh]
  have ha (u : ℝ) (hu : 0 ≤ u) : ∀ i, HC (atTime W T E u i) := by
    obtain ⟨_,_,_,_,hq⟩ := mid_write hev hm hw E he' hu (hst u hu)
    exact hq.2.2.2.2.1
  let g (u : ℝ) := ∑ i, D p.kind β (energy h) l (atTime W T E u i)
  obtain ⟨bad,hbad⟩ := hev.2.2.2 t ht
  have hcont : ContinuousOn (budget W T E) (Icc 0 t) :=
    continuousOn_finsetSum _ fun i _ =>
      (potential_cont W).comp_continuousOn ((hev.2.1 (seed E i)).mono Icc_subset_Ici_self)
  have hd (u : ℝ) (hu : u ∈ Ioo 0 t) (hreg : u ∉ bad) :
      ∃ v, HasDerivAt (budget W T E) v u ∧ 2*p.r₀*g u ≤ -v := by
    refine ⟨_,budget_deriv hw E u (hbad u hu hreg).2 (ha u hu.1.le),?_⟩
    unfold g
    rw [Finset.mul_sum,← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := (hl u hu.1.le).2 (atTime W T E u i)
    unfold W at *
    linarith only [hi]
  obtain ⟨u,hu,_,hg⟩ := good_time ht p.hr bad _ g hcont
    (fun v hv => budget_bound hw (hs_G hh β) T E v (ha v hv)) hd
  obtain ⟨Q,_,hQ,hq,_⟩ := mid_write hev hm hw E he' hu.1.le (hst u hu.1.le)
  obtain ⟨P,hP⟩ := mid_reader hev hm hu.1.le hu.2.le E Q hQ R
  refine ⟨l,Q,P,hf,?_,by rwa [hP],?_⟩
  · rwa [← G_sq hh]
  · simpa only [seed,hQ,Function.comp_apply] using! hg

end TwoD.A
