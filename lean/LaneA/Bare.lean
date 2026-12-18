import LaneA.Charge
import LaneA.Frame
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.A
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000


open Real

theorem obs_lower {c : Convention} {β : ℝ} (hb : 0 < β) {H : Alg d} (hh : H.IsHermitian)
    (F : Tests d) (X : Alg d) (x : S) (a : Labels d x) {B Q : ℝ} (hn : 0 ≤ B) (hq : 0 ≤ Q)
    (h : ∀ z ∈ window, B ≤ Q * observed β H (jump c β z H (letter F x a)) X) :
    B ≤ Q * D c β H (orthList F) X := by
  let _ := config_ne d
  let v (y : S) (j : Labels d y) (z : ℝ) := observed β H (jump c β z H (letter F y j)) X
  let r (y : S) (j : Labels d y) := ∫ z, v y j z ∂obsMeasure c
  have hr (y j) : 0 ≤ r y j := integral_nonneg fun _ => obs_nn hb _ _ _
  have hl : r x a ≤ D c β H (orthList F) X := by
    rw [polarize _ _ _ _ _ hb hh,obsForm]
    simp only [realAvg_eq]
    exact (Finset.single_le_sum (f := r x) (fun j _ => hr _ _) (Finset.mem_univ a)).trans
      (Finset.single_le_sum (f := fun y => ∑ j, r y j)
        (fun y _ => Finset.sum_nonneg fun j _ => hr _ _) (Finset.mem_univ x))
  apply le_trans _ (mul_le_mul_of_nonneg_left hl hq)
  have hi : Integrable (v x a) (obsMeasure c) :=
    (obs_single hh (site_hermitian _ _ (F.herm x a)) hb c X).1
  have he := bound_avg (obs_mass c).1 hi (fun _ => obs_nn hb _ _ _) hq
    (f := fun _ => B) (integrableOn_const (obs_mass c).1) h
  rw [setIntegral_const,smul_eq_mul] at he
  exact (le_mul_of_one_le_left hn (obs_mass c).2).trans he

def price (b : Bounds) (β : ℝ) (c : Convention) (R : ℝ) :=
  timeCost β * (scanCost b c R)^power b

theorem price_pos (b : Bounds) {β : ℝ} (hb : 0 < β) (c : Convention) {R : ℝ} (hr : 0 < R) :
    0 < price b β c R := mul_pos (timeCost_pos hb) (Real.rpow_pos_of_pos (scanCost_pos _ _ hr) _)

def Detect (b : Bounds) (β : ℝ) (c : Convention) (R ε : ℝ) : Prop :=
  ∀ g ∈ family (smoothCost b β), ∀ w ∈ Icc (-R) R,
    ε ≤ ∫ u in window, ‖scan (precision c) g u w‖ ^ power b

theorem single_charge {b : Bounds} {β : ℝ} {h : Interaction d} (hh : Bounded b β h)
    (hb : 0 < β) {c : Convention} {R ε : ℝ} (hr : 0 < R) (hc : Calibrated c β R)
    (hd : Detect b β c R ε) (F : Tests d) (X : Alg d) (hx : ‖X‖ ≤ 4)
    {B : ℝ} (hB : 0 < B) (he : BoundsAll b β (energy h) X F B) (x : S) (a : Labels d x)
    (U V : Alg d) (P : Proj (Config d)) (t : ℝ)
    (hu : Wing (β • energy h) (-(s₀ b/2)) U 1)
    (hv : Wing (β • energy h) (s₀ b/2) V 1) (hp : ‖P‖ ≤ 1)
    (ht : sizeAt β B t / 2 ≤ ‖signal (β • energy h) (energy h) (letter F x a) X U V P t‖)
    (z : ℝ) (hz : z ∈ window) :
    B^power b * ε ≤ price b β c R * observed β (energy h) (jump c β z (energy h) (letter F x a)) X := by
  let _ := config_ne d
  let H := energy h
  let J := jump c β z H (letter F x a)
  let g := normalize (signal (β • H) H (letter F x a) X U V P) t (sizeAt β B t)
  let w := center β z c
  have hg : g ∈ family (smoothCost b β) := normalize_signal hh hB he hb x a hu hv hp t ht
  have hg' := (family_equicont (g := fun _ : Unit => g) (fun _ => hg)).continuous ()
  have hi := (obs_data (energy_hermitian h) hb J X).1
  apply (mul_le_mul_of_nonneg_left (hd g hg _ (hc z hz).2.2) (Real.rpow_nonneg hB.le _)).trans
  apply bound_shift hi (fun v => mul_nonneg (kernel_pos hb v).le (sq_nonneg _))
    t (offset z c) (price_pos b hb c hr).le
    ((scan_cont (precision_pos c) hg' hg.1 w).norm.rpow_const (fun _ => Or.inr (power_pos b).le))
  intro u hu'
  have hy := scan_estimate hh hr hc F X hx x a hu hv hp (sizeAt_pos hB β t) hz t u
  exact power_charge b hb t (offset_le hz c) (abs_le.mpr hu') hB.le (scanCost_pos b c hr).le
    (norm_nonneg _) (Real.sqrt_nonneg _) hy


def Bare (b : Bounds) (β : ℝ) (c : Convention) (C : ℝ) : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] (e : Sites S) (h : Interaction e), Bounded b β h →
    ∀ (F : Tests e) X, ‖X‖ ≤ 4 →
    BoundsAll b β (energy h) X F (C * (D c β (energy h) (orthList F) X)^(alpha b/2))

theorem bare (b : Bounds) (β : ℝ) (hb : 0 < β) (c : Convention) :
    ∃ C, 0 < C ∧ Bare b β c C := by
  obtain ⟨R,hr,hc⟩ := calibrate c β
  obtain ⟨ε,hε,hd⟩ := observe_uniform (power_pos b) (precision c) (smoothCost b β) R
    (precision_pos c) (smoothCost_pos b hb).le
  have hp := price_pos b hb c hr
  let C := (price b β c R / ε) ^ (alpha b / 2)
  have hC : 0 < C := Real.rpow_pos_of_pos (div_pos hp hε) _
  refine ⟨C,hC,?_⟩
  intro S _ _ e h hh F X hx
  obtain ⟨B,hB,he,hpeak⟩ := peak hh hb X F
  let E := D c β (energy h) (orthList F) X
  have hE : 0 ≤ E := D_nn _ _ _ _ _ hb (energy_hermitian h)
  have hl : B ≤ C * E ^ (alpha b / 2) := by
    rcases hB.eq_or_lt with hz|hz
    · rw [← hz]
      exact mul_nonneg hC.le (Real.rpow_nonneg hE _)
    obtain ⟨x,a,U,V,P,t,hu,hv,hp',ht⟩ := hpeak hz
    have h1 : B^power b * ε ≤ price b β c R * E :=
      obs_lower hb (energy_hermitian h) F X x a
        (mul_nonneg (Real.rpow_nonneg hB _) hε.le) hp.le
        (single_charge hh hb hr hc hd F X hx hz he x a U V P t hu hv hp' ht)
    have h2 := (le_div_iff₀ hε).mpr h1
    rw [mul_div_right_comm] at h2
    have h3 := Real.rpow_le_rpow (Real.rpow_nonneg hB _) h2 (half_pos (alpha_pos b)).le
    rw [← Real.rpow_mul hB,show power b * (alpha b/2) = 1 by
      have := alpha_pos b;unfold power;field_simp,Real.rpow_one,
      Real.mul_rpow (div_nonneg hp.le hε.le) hE] at h3
    exact h3
  intro t x a
  exact good_mono (he t x a) (mul_le_mul_of_nonneg_right hl (exp_pos _).le)

theorem filtered (b : Bounds) (β : ℝ) (hb : 0 < β) (c : Convention) :
    ∃ q C : ℝ, 1 < q ∧ 1 < C ∧ ∀ (S : Type) [Fintype S] [DecidableEq S]
    (e : Sites S) (h : Interaction e), Bounded b β h →
    ∀ (F : Tests e) X, ‖X‖ ≤ 4 → ∀ m n U V, WordAt F (energy h) m U → WordAt F (energy h) n V →
    ∀ x j t, let H := energy h
    kmsNorm (G β H) (U * bracket (turn H t (letter F x j)) X * V) ≤
      q^(m+n)*C*Real.exp (C*|t|)*(D c β H (orthList F) X)^(alpha b/2) := by
  obtain ⟨K,hk,hb'⟩ := bare b β hb c
  let C := 1+K+rateExp β
  have hr := rateExp_pos hb
  have hc : 1 < C := by unfold C;linarith
  refine ⟨unitCost b,C,unitCost_ge b,hc,?_⟩
  intro S _ _ e h hh F X hx m n U V hu hv x j t H
  have h0 := one_pos.trans (unitCost_ge b)
  have he := product_est (pow_pos h0 m) (pow_pos h0 n) (word_wing hh hu (half_left b))
    (word_wing hh hv (half_right b)) (bracket (turn H t (letter F x j)) X) _
    (hb' S e h hh F X hx t x j)
  rw [liftK_norm (scaled_herm (energy_hermitian h) β),G_scale,← pow_add,sizeAt] at he
  apply he.trans
  have h1 : K ≤ C := by unfold C;linarith
  have h2 : rateExp β ≤ C := by unfold C;linarith
  have h3 := D_nn c β H (orthList F) X hb (energy_hermitian h)
  change unitCost b ^ (m+n) * (K * (D c β H (orthList F) X)^(alpha b/2) * _) ≤ _
  rw [mul_right_comm K,← mul_assoc,← mul_assoc]
  gcongr

end TwoD.A
