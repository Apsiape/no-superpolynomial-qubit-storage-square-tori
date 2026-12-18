import LaneA.Limit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.A
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000


/-- One polynomial cutoff handles all times past it, including equality. -/
theorem eventual_power {K r θ a : ℝ} (hr : 0 < r) (hθ : 0 < θ)
    (he : a + θ - K * r * θ < 0) {C D δ : ℝ} (hc : 0 < C) (hd : 0 < D)
    (hδ : 0 < δ) :
    ∀ᶠ N : ℝ in atTop, ∀ t : ℝ, N^K ≤ t →
      C * N^a * (D * N * t^(-r))^θ < δ := by
  have hlim : Tendsto (fun N : ℝ => C * D^θ * N^(a+θ-K*r*θ)) atTop (𝓝 0) := by
    simpa only [neg_neg,mul_zero] using
      (tendsto_rpow_neg_atTop (neg_pos.mpr he)).const_mul (C * D^θ)
  filter_upwards [hlim.eventually (gt_mem_nhds hδ),eventually_gt_atTop (0:ℝ)] with N hn hN
  intro t ht
  have hp := Real.rpow_pos_of_pos hN K
  have ht0 := hp.trans_le ht
  calc
    _ ≤ C * N^a * (D * N * (N^K)^(-r))^θ := by
      have hh := Real.rpow_le_rpow_of_nonpos hp ht (neg_nonpos.mpr hr.le)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_left hh (by positivity)) hθ.le) (by positivity)
    _ = C * D^θ * N^(a+θ-K*r*θ) := by
      rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow hd.le hN.le,
        ← Real.rpow_mul hN.le,← Real.rpow_mul hN.le,
        show a+θ-K*r*θ = a+θ+K*(-r)*θ by ring,Real.rpow_add hN,Real.rpow_add hN]
      ring
    _ < δ := hn

theorem score_decay (b : Bounds) {K C δ : ℝ} (hc : 0 < C) (hδ : 0 < δ)
    (he : 1 - K * (alpha b/2) < 0) :
    ∀ᶠ N : ℝ in atTop, ∀ t : ℝ, N^K ≤ t →
      C * N * t^(-alpha b / 2) < δ/4 := by
  have h := eventual_power (K := K) (a := 0) (half_pos (alpha_pos b)) one_pos
    (by linarith) one_pos hc (show 0 < δ/4 by positivity)
  simpa only [Real.rpow_one,Real.rpow_zero,one_mul,neg_div] using h

theorem rated_pair {b : Bounds} {β δ t C : ℝ} {H : Alg d} {F : Tests d} {A : Axis → Alg d}
    (hδ : 0 < δ) (hh : H.IsHermitian) (ha : Rated b C β δ t H F A)
    (hloss : C * Fintype.card S * t^(-alpha b/2) < δ/4) :
    ∃ i j, δ/2 ≤ rightNorm (G β H) (bracket (A i) (A j)) := by
  let _ := config_ne d
  obtain ⟨E,R,X,_,h,hs,_⟩ := ha
  by_contra! hn
  have he : hsSq (G β H) = 1 := by rw [← hs_sq,hs_G hh]; norm_num
  have hp := classical_bound (G_pd hh β).isHermitian he h (fun i j => (hn i j).le) R
  linarith

theorem pair_limit (b : Bounds) (β C : ℝ) (hc : 0 < C) : PairLimit b β C := by
  intro S instS instD instN e h F δ t A hδ hsuper ha
  let N (n : ℕ) : ℝ := Fintype.card (S n)
  let K := 2 / (alpha b / 2)
  have hp := half_pos (alpha_pos b)
  have hK : 0 < K := by unfold K; positivity
  have he : 1 - K*(alpha b/2) < 0 := by rw [show K*(alpha b/2)=2 from div_mul_cancel₀ _ hp.ne']; norm_num
  have hl : ∀ᶠ n in atTop, C * N n * (t n)^(-alpha b/2) < δ/4 := by
    filter_upwards [hsuper.1.eventually (score_decay b hc hδ he),
      (hsuper.2 K hK).eventually (eventually_ge_atTop 1),
      hsuper.1.eventually (eventually_gt_atTop 0)] with n h1 h2 h3
    have h3' : 0 < N n := h3
    exact h1 _ ((one_le_div (Real.rpow_pos_of_pos h3' K)).mp h2)
  let c := fun n i j => rightNorm (G β (energy (h n))) (bracket (A n i) (A n j))
  have hv : ∀ᶠ n in atTop, ∃ i j, δ/2 ≤ c n i j := by
    filter_upwards [hl] with n hn
    exact rated_pair hδ (energy_hermitian (h n)) (ha n).2.2 hn
  refine ⟨δ/2,half_pos hδ,hv,?_⟩
  obtain ⟨i,hi⟩ := frequently_exists.mp hv.frequently
  obtain ⟨j,hj⟩ := frequently_exists.mp hi
  obtain ⟨φ,hm,hφ⟩ := extraction_of_frequently_atTop hj
  refine ⟨i,j,φ,?_,hm,hφ⟩
  rintro rfl
  have hz := hφ 0
  simp [c,rightNorm,bracket,hs,hsSq] at hz
  linarith

def UniformRate : Prop :=
  ∀ (b : Bounds) (β : ℝ), 0 < β → ∀ p : Floor,
    ∃ C : ℝ, 0 < C ∧ Rate b β p C

theorem prop_of_rate (h : UniformRate) : Proposition34_statement := by
  intro b β hβ p
  obtain ⟨C,hc,hr⟩ := h b β hβ p
  exact ⟨C,hc,hr,pair_limit b β C hc⟩


theorem cutoff (b : Bounds) {θ : ℝ} (hθ : 0 < θ) (a : ℝ) :
    ∃ K : ℝ, 0 < K ∧ 1 - K*(alpha b/2) < 0 ∧
      1 + alpha b/2 - K*xi b*(alpha b/2) < 0 ∧ a+θ-K*xi b*θ < 0 := by
  let η := alpha b/2
  have hη : 0 < η := half_pos (alpha_pos b)
  have hx := xi_pos b
  obtain ⟨K,hK⟩ := exists_gt (max 0 (max (1/η) (max ((1+η)/(xi b*η)) ((a+θ)/(xi b*θ)))))
  simp only [max_lt_iff, div_lt_iff₀ hη,div_lt_iff₀ (mul_pos hx hη),
    div_lt_iff₀ (mul_pos hx hθ)] at hK
  refine ⟨K,hK.1,sub_neg.mpr hK.2.1,sub_neg.mpr ?_,sub_neg.mpr ?_⟩
  · rw [mul_assoc]; exact hK.2.2.1
  · rw [mul_assoc]; exact hK.2.2.2

theorem coeff_grad {b : Bounds} {β δ t C : ℝ} {H : Alg d} {F : Tests d} {A : Axis → Alg d}
    (ha : Rated b C β δ t H F A) (i : Axis) :
    grad F (G β H) (A i) ≤ C * Fintype.card S * t^(-xi b) := by
  obtain ⟨_,_,X,_,_,_,h⟩ := ha
  have h1 : grad F (G β H) (A i) ≤ ∑ j, grad F (G β H) (A j) :=
    Finset.single_le_sum (f := fun j => grad F (G β H) (A j))
      (fun _ _ => grad_nonneg _ _ _) (Finset.mem_univ i)
  exact h1.trans ((le_add_of_nonneg_left (jointGrad_nonneg F _ X)).trans h)

/-- The exponent is chosen using only the local bounds, β, and B at p = 1. -/
theorem storage_of_rate (rate : UniformRate) (B : TheoremB_statement) : TheoremA_statement := by
  intro d₀ r J z β hβ
  let b := boxBounds 2 d₀ r J z β
  obtain ⟨θ,hθ,hB⟩ := B d₀ r J z β hβ
  obtain ⟨C,a,hc,_,hbound⟩ := hB 1 one_pos
  obtain ⟨K,hK,h1,_,h3⟩ := cutoff b hθ a
  refine ⟨K,hK,?_⟩
  intro p δ hδ
  obtain ⟨D,hd,hr⟩ := rate b β hβ p
  have hsmall := eventual_power (xi_pos b) hθ h3 hc (show 0 < 2*D by positivity)
    (show 0 < δ/4 by positivity)
  have htail : ∀ᶠ N : ℝ in atTop, C * N^(-(1:ℝ)) < δ/4 := by
    have ht : Tendsto (fun N : ℝ => C * N^(-(1:ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop one_pos).const_mul C
    exact ht.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1
    (tendsto_natCast_atTop_atTop.eventually ((score_decay b hd hδ h1).and (hsmall.and htail)))
  refine ⟨N₀,?_⟩
  intro L hL hsize t ht e h hh T hT E hE R
  by_contra! hs
  let _ : NeZero L := ⟨(show 0 < L from hL).ne'⟩
  let N : ℝ := ((L^2 : ℕ) : ℝ)
  have hn : (Fintype.card (Torus L) : ℝ) = N := by simp [N,Torus,pow_two]
  have hN : 1 ≤ N := by unfold N; exact_mod_cast (show 1 ≤ L^2 by exact one_le_pow₀ hL)
  have ht' : 1 ≤ t := (Real.one_le_rpow hN hK.le).trans ht
  obtain ⟨F⟩ := tests_exist e
  obtain ⟨A,hA⟩ := hr _ e h (sheet_bounded hβ hh) F δ t hδ ht' ⟨T,E,R,hT,hE,hs⟩
  obtain ⟨hloss,herr,htail'⟩ := hN₀ (L^2) hsize
  obtain ⟨i,j,hij⟩ := rated_pair hδ (energy_hermitian h) hA (by rw [hn]; exact hloss t ht)
  have hhc : ∀ i, HC (A i) := by
    obtain ⟨_,_,_,_,hrat,_,_⟩ := hA
    exact hrat.2.2.2.2.1
  let W := G β (energy h)
  have hgrad : grad F W (A i) + grad F W (A j) ≤ 2*D*N*t^(-xi b) := by
    have hi := coeff_grad hA i
    have hj := coeff_grad hA j
    rw [hn] at hi hj
    unfold W
    linarith
  have hpair := hij.trans (hbound L hL e h hh F (A i) (A j) (hhc i) (hhc j))
  have hg := Real.rpow_le_rpow (add_nonneg (grad_nonneg _ _ _) (grad_nonneg _ _ _)) hgrad hθ.le
  have hf := mul_le_mul_of_nonneg_left hg (show 0 ≤ C * N^a by positivity)
  have hrhs := hf.trans_lt (herr t ht)
  exact (not_lt_of_ge hpair) ((add_lt_add hrhs htail').trans_eq (by ring))

end TwoD.A
