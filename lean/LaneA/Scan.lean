import LaneA.Signal
import LaneA.Shape
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.A
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 220000


open Real

theorem signal_scan [Nonempty ι] {H : Op ι} (hh : H.IsHermitian) (K A X U V : Op ι)
    (P : Proj ι) (t u a w : ℝ) (ha : 0 < a) :
    scan a (fun v => signal K H A X U V P (t+v)) u w =
      P (readMap K X U V (spread H A a (t+u) w)) := by
  have h := spread_int hh ha A (t+u) w
  rw [scan,spread,← (readMap K X U V).integral_comp_comm h,
    ← P.integral_comp_comm ((readMap K X U V).integrable_comp h)]
  simp only [signal,map_smul,smul_eq_mul,add_assoc]

theorem normalize_scan (g : ℝ → ℂ) (t u a w : ℝ) {M : ℝ} (hm : 0 < M) :
    (M:ℂ) * scan a (normalize g t M) u w = scan a (fun v => g (t+v)) u w := by
  rw [scan,scan,← integral_const_mul]
  have hn := Complex.ofReal_ne_zero.mpr hm.ne'
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only [normalize]
  field_simp

theorem scan_link [Nonempty ι] {H : Op ι} (hh : H.IsHermitian) (K A X U V : Op ι)
    (P : Proj ι) (t u β z : ℝ) (c : Convention) {M : ℝ} (hm : 0 < M) :
    amplitude c β z * ((M:ℂ) * scan (precision c) (normalize (signal K H A X U V P) t M)
      u (center β z c)) =
      P (readMap K X U V (turn H (t+u-offset z c) (hat c β z H A))) := by
  rw [normalize_scan _ _ _ _ _ hm,signal_scan hh _ _ _ _ _ _ _ _ _ _ (precision_pos c),
    hat_spread hh,sub_add_cancel,map_smul,map_smul,smul_eq_mul]

def window := Icc (-1:ℝ) 1

def Calibrated (c : Convention) (β R : ℝ) : Prop :=
  ∀ z ∈ window, ‖amplitude c β z‖ ≤ R ∧ 1 ≤ R * ‖amplitude c β z‖ ∧
    center β z c ∈ Icc (-R) R

theorem calibrate (c : Convention) (β : ℝ) : ∃ R, 0 < R ∧ Calibrated c β R := by
  have h := amplitude_cont c β
  have hi : Continuous (fun z => (amplitude c β z)⁻¹) := h.inv₀ (amplitude_ne c β)
  have hc : IsCompact window := isCompact_Icc
  obtain ⟨a,ha⟩ := hc.exists_bound_of_continuousOn h.continuousOn
  obtain ⟨b,hb⟩ := hc.exists_bound_of_continuousOn hi.continuousOn
  obtain ⟨d,hd⟩ := hc.exists_bound_of_continuousOn (center_cont c β).continuousOn
  let R := max 1 (max a (max b d))
  have hr : 1 ≤ R := le_max_left .. 
  have hx : max a (max b d) ≤ R := le_max_right ..
  obtain ⟨hax,hbd⟩ := max_le_iff.mp hx
  obtain ⟨hbx,hdx⟩ := max_le_iff.mp hbd
  refine ⟨R,one_pos.trans_le hr,fun z hz => ⟨(ha z hz).trans hax,?_,?_⟩⟩
  · have h1 := (hb z hz).trans hbx
    rw [norm_inv,inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (amplitude_ne c β z))] at h1
    exact h1
  · apply abs_le.mp
    rw [← Real.norm_eq_abs]
    exact (hd z hz).trans hdx

def scanCost (b : Bounds) (c : Convention) (R : ℝ) :=
  R * (2 * (R * (radius (precision c) * width b)) * 4) ^ (1-alpha b)

theorem scanCost_pos (b : Bounds) (c : Convention) {R : ℝ} (hr : 0 < R) :
    0 < scanCost b c R := by
  have := radius_pos (precision_pos c)
  have := width_pos b
  unfold scanCost
  positivity

theorem scan_estimate {b : Bounds} {β : ℝ} {h : Interaction d} (hh : Bounded b β h)
    {c : Convention} {R : ℝ} (hr : 0 < R) (hc : Calibrated c β R)
    (F : Tests d) (X : Alg d) (hx : ‖X‖ ≤ 4) (x : S) (a : Labels d x)
    {U V : Alg d} (hu : Wing (β • energy h) (-(s₀ b/2)) U 1)
    (hv : Wing (β • energy h) (s₀ b/2) V 1) {P : Proj (Config d)} (hp : ‖P‖ ≤ 1)
    {M : ℝ} (hm : 0 < M) {z : ℝ} (hz : z ∈ window) (t u : ℝ) :
    let H := energy h
    let A := letter F x a
    let g := normalize (signal (β • H) H A X U V P) t M
    let Y := bracket (turn H (t+u-offset z c) (hat c β z H A)) X
    M * ‖scan (precision c) g u (center β z c)‖ ≤
      scanCost b c R * (kmsNorm (G β H) Y)^(alpha b) := by
  let _ := config_ne d
  intro H A g Y
  have hk := energy_hermitian h
  have hn := scaled_herm hk β
  have h1 := wing_est b hn hu hv Y
  rw [liftK_norm hn Y,G_scale] at h1
  have hy : ‖Y‖ ≤ 2 * (R * (radius (precision c) * width b)) * 4 := by
    unfold Y
    apply (bracket_norm _ _).trans
    rw [hat_spread hk,norm_smul]
    have hh1 := (hc z hz).1
    have h2 := radius_pos (precision_pos c)
    apply mul_le_mul _ hx (norm_nonneg _) (by have := width_pos b; positivity)
    refine mul_le_mul_of_nonneg_left (mul_le_mul hh1 ?_ (norm_nonneg _) hr.le) (by norm_num)
    exact (spread_norm hk _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (letter_norm hh _ _ _) h2.le)
  have hw : 0 ≤ kmsNorm (G β H) Y := Real.sqrt_nonneg _
  have ho := (proj_norm hp (readMap (β • H) X U V
    (turn H (t+u-offset z c) (hat c β z H A)))).trans h1
  rw [← scan_link hk _ _ _ _ _ _ _ _ _ _ _ hm,norm_mul,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm] at ho
  apply (le_mul_of_one_le_left (mul_nonneg hm.le (norm_nonneg _)) (hc z hz).2.1).trans
  rw [mul_assoc,scanCost,mul_assoc]
  have ha := (alpha_lt b).le
  exact mul_le_mul_of_nonneg_left (ho.trans
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) hy (sub_nonneg.mpr ha))
      (Real.rpow_nonneg hw _))) hr.le

end TwoD.A

