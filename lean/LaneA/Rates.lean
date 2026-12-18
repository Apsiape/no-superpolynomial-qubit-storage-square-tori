import LaneA.Right
import LaneA.Mean
import LaneA.Bridge
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.A
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000


open Real

def stripCost (b : Bounds) (β : ℝ) :=
  2 * (2 * width b) * (exp ((s₀ b*β)^2/2) * 4)

theorem stripCost_pos (b : Bounds) (β : ℝ) : 0 < stripCost b β := by
  have hw := width_pos b
  unfold stripCost
  positivity

theorem imaginary_bound {b : Bounds} {β : ℝ} {h : Interaction d} (hh : Bounded b β h)
    (F : Tests d) (x : S) (a : Labels d x) {X : Alg d} (hx : ‖X‖ ≤ 4) :
    let K := β • energy h
    ‖kick K (s₀ b) (bracket (letter F x a) (smooth (energy h) X))‖ ≤ stripCost b β := by
  intro K
  have hk := energy_hermitian h
  have hu : ‖kick K (s₀ b) (letter F x a)‖ ≤ 2 * width b :=
    (short_kick hh (by rw [Finset.card_singleton]; exact b.hm)
      (letter_local F x a) (le_of_eq (abs_of_pos (s₀_pos b)))).trans
      (mul_le_mul_of_nonneg_left (letter_norm hh _ _ _) (by norm_num))
  have hv : ‖kick K (s₀ b) (smooth (energy h) X)‖ ≤ exp ((s₀ b*β)^2/2) * 4 := by
    unfold K
    rw [kick_scaled]
    exact (smooth_bound _ _ _ hk).trans (mul_le_mul_of_nonneg_left hx (exp_pos _).le)
  rw [kick_bracket]
  apply (bracket_norm _ _).trans
  have hw := width_pos b
  unfold stripCost
  gcongr

def localRate (b : Bounds) (β M : ℝ) :=
  ((stripCost b β)^(1-fraction b) * (meanCost β * M)^(fraction b))^2

theorem convert_rate [Nonempty ι] (b : Bounds) (β : ℝ) {K : Op ι} (hk : K.IsHermitian)
    {M t : ℝ} (hm : 0 ≤ M) (ht : 0 < t) (Y : Op ι)
    (hi : ‖kick K (s₀ b) Y‖ ≤ stripCost b β)
    (hl : ‖liftK K Y‖ ≤ meanCost β * (M * t^(-alpha b/2))) :
    hsSq (Y * G 1 K) ≤ localRate b β M * t^(-xi b) := by
  have hp := stripCost_pos b β
  have hw := meanCost_pos β
  have h1 := fraction_pos b
  have h2 := sub_nonneg.mpr (fraction_lt b).le
  have he : hs (Y * G 1 K) ≤
      (stripCost b β)^(1-fraction b) * (meanCost β * (M * t^(-alpha b/2)))^(fraction b) := by
    apply (right_strip b hk Y).trans
    exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hi h2)
      (Real.rpow_le_rpow (norm_nonneg _) hl h1.le) (by positivity) (by positivity)
  rw [← hs_sq]
  apply (pow_le_pow_left₀ (hs_nn _) he 2).trans
  rw [← mul_assoc (meanCost β),Real.mul_rpow (mul_nonneg hw.le hm)
    (Real.rpow_nonneg ht.le _),← Real.rpow_mul ht.le,← mul_assoc,mul_pow,localRate,
    ← Real.rpow_mul_natCast ht.le]
  have he' : (-alpha b/2 * fraction b)*((2:ℕ):ℝ) = -xi b := by
    push_cast; unfold xi fraction; ring
  rw [he']

theorem grad_rate {b : Bounds} {β : ℝ} {h : Interaction d} (hh : Bounded b β h)
    {F : Tests d} {X : Alg d} (hx : ‖X‖ ≤ 4) {M t : ℝ} (hm : 0 ≤ M) (ht : 0 < t)
    (he : BoundsAll b β (energy h) X F (M * t^(-alpha b/2))) :
    grad F (G β (energy h)) (smooth (energy h) X) ≤
      width b * localRate b β M * Fintype.card S * t^(-xi b) := by
  let _ := config_ne d
  let H := energy h
  have hk := scaled_herm (energy_hermitian h) β
  have hy (x : S) (a : Labels d x) :
      hsSq (bracket (letter F x a) (smooth H X) * G β H) ≤ localRate b β M * t^(-xi b) := by
    have h0 := convert_rate b β hk hm ht _ (imaginary_bound hh F x a hx)
      (mean_local (mul_nonneg hm (Real.rpow_nonneg ht.le _)) he x a)
    rwa [G_scale] at h0
  unfold grad
  calc
    _ ≤ ∑ _x : S, width b * (localRate b β M * t^(-xi b)) := by
      refine Finset.sum_le_sum fun x _ => ?_
      apply (Finset.sum_le_card_nsmul _ _ _ (fun a _ => hy x a)).trans
      rw [Finset.card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (label_count hh x)
        (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ht.le _))
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul];ring

def energyCost (b : Bounds) (β M : ℝ) :=
  meanCost β * ((b.I₀:ℝ) * termCost b / β) * M

theorem score_rate {b : Bounds} {β : ℝ} {h : Interaction d} (hh : Bounded b β h) (hb : 0 < β)
    {F : Tests d} {X : Alg d} {M t : ℝ} (hm : 0 ≤ M) (ht : 0 < t)
    (he : BoundsAll b β (energy h) X F (M * t^(-alpha b/2))) (O : Alg d) (ho : HC O) :
    let H := energy h
    let W := G β H
    (trace (W*X*W*O)).re - (trace (W*smooth H X*W*O)).re ≤
      energyCost b β M * Fintype.card S * t^(-alpha b/2) := by
  intro H W
  let _ := config_ne d
  have hk := energy_hermitian h
  have he0 : Each b (β • H) H X F 0 (M * t^(-alpha b/2)) := by
    simpa only [sizeAt,abs_zero,mul_zero,Real.exp_zero,mul_one] using he 0
  have h0 := good_energy hh (mul_nonneg hm (Real.rpow_nonneg ht.le _)) he0 hb
  apply (score_loss hk β X (smooth H X) O ho).trans
  apply (mean_error hk hb X).trans
  apply (mul_le_mul_of_nonneg_left h0 (meanCost_pos _).le).trans
  unfold energyCost
  apply le_of_eq;ring

def allow (b : Bounds) (p : Floor) (C : ℝ) :=
  C * ((4 / p.r₀) / p.f₀)^(alpha b/2)

theorem allow_pos (b : Bounds) (p : Floor) {C : ℝ} (hc : 0 < C) :
    0 < allow b p C := by
  have := p.hr
  have := p.hf
  unfold allow
  positivity

theorem floor_bound {b : Bounds} {β : ℝ} {h : Interaction d} (hh : Bounded b β h)
    (hb : 0 < β) {C : ℝ} (hc : 0 < C) {p : Floor} (ha : Bare b β p.kind C)
    (F : Tests d) {l : Letters d} (hf : Frame p.f₀ l) {X : Alg d}
    (hx : ‖X‖ ≤ 4) {t : ℝ} (ht : 0 < t)
    (hd : D p.kind β (energy h) l X ≤ (4/p.r₀)/t) :
    BoundsAll b β (energy h) X F (allow b p C * t^(-alpha b/2)) := by
  have hk := energy_hermitian h
  have he := (frame_form p.kind β _ _ _ F X hb hk hf).trans hd
  have hj := (le_div_iff₀ p.hf).mpr (show D p.kind β (energy h) (orthList F) X * p.f₀ ≤ (4/p.r₀)/t by
    rw [mul_comm]; exact he)
  rw [div_right_comm,div_eq_mul_inv] at hj
  have hr := p.hr
  have hfr := p.hf
  have hg := Real.rpow_le_rpow (D_nn _ _ _ _ _ hb hk) hj (half_pos (alpha_pos b)).le
  rw [Real.mul_rpow (by positivity) (inv_nonneg.mpr ht.le),
    Real.inv_rpow ht.le,← Real.rpow_neg ht.le,← neg_div] at hg
  intro u x a
  apply good_mono (ha S d h hh F X hx u x a)
  simp only [sizeAt,allow,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hg (Real.exp_pos _).le) hc.le

theorem uniform_regularize : UniformRegularize := by
  intro b β hb p
  obtain ⟨C,hc,ha⟩ := bare b β hb p.kind
  let M := allow b p C
  let R := width b * localRate b β M
  let Q := energyCost b β M
  have hm : 0 < M := allow_pos b p hc
  have hr : 0 ≤ R := mul_nonneg (width_pos b).le (sq_nonneg _)
  refine ⟨1 + max R Q,add_pos_of_pos_of_nonneg one_pos (hr.trans (le_max_left ..)),?_⟩
  intro S _ _ _ d h hh F l hf t ht E he W A hd
  let _ := config_ne d
  have htime := one_pos.trans_le ht
  have hk := energy_hermitian h
  obtain ⟨Y,hy⟩ := coeff_ratio W (G_pd hk β) E (by rw [G_sq hk];exact he)
  obtain ⟨P,hP,hs⟩ := heat_write hk β E he
  refine ⟨P,hP,?_⟩
  intro B i
  have hi : D p.kind β (energy h) l (A i) ≤ (4/p.r₀)/t :=
    (Finset.single_le_sum (f := fun i => D p.kind β (energy h) l (A i))
      (fun j _ => D_nn _ _ _ _ _ hb hk) (Finset.mem_univ i)).trans hd
  have hx : ‖A i‖ ≤ 4 := (hy.2.2.2.2.1 i).2.trans (by norm_num)
  have hm' := floor_bound hh hb hc ha F hf hx htime hi
  have hB : B i = smooth (energy h) (A i) := hs i
  rw [hB]
  constructor
  · apply (grad_rate hh hx hm.le htime hm').trans
    have hh' : width b * localRate b β M ≤ 1+max R Q :=
      (le_max_left R Q).trans (le_add_of_nonneg_left one_pos.le)
    gcongr
  · intro O ho
    apply (score_rate hh hb hm.le htime hm' O ho).trans
    have hh' : energyCost b β M ≤ 1+max R Q :=
      (le_max_right R Q).trans (le_add_of_nonneg_left one_pos.le)
    gcongr

end TwoD.A

