import LaneD.Pointwise
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

open Real

theorem lineCost_nn {β : ℝ} {H : Alg d} (hh : H.IsHermitian) (hb : 0 < β)
    (c : Convention) (F : Tests d) (ρ : Op (Config d × κ)) : 0 ≤ lineCost c β H F ρ :=
  integral_nonneg fun _ => mul_nonneg (exp_pos _).le (jointForm_nn hh hb c F _)

def Scans (b : Bounds) (β : ℝ) (c : Convention) (s R ε : ℝ) :=
  ∀ g ∈ family (smoothCost b β), ∀ w ∈ Icc (-R) R,
    ε ≤ ∫ u in window, ‖scan (precision c) g u w‖ ^ s⁻¹

theorem pay_peak [Nonempty κ] {b : Bounds} {β s R ε : ℝ} {h : Interaction d} {c : Convention}
    (hh : Bounded b β h) (hb : 0 < β) (hr : 0 < R)
    (hc : BareCalibration c β R) (hs : 0 < s) (hs' : s ≤ 1/4) (hs'' : s ≤ s₀ b)
    (he : 0 < ε) (hd : Scans b β c s R ε) (F : Tests d) (ρ : Op (Config d × κ))
    (v : ℝ) {B : ℝ} (hB : 0 < B)
    (ht : UniformTrack (vertical s v) β (energy h) (powM ρ (vertical s v)) F B)
    (x : S) (a : Labels d x) {f : ℂ → Op (Config d × κ)} (hf : DualTest f) (t : ℝ)
    (hp : let z := vertical s v
      sizeAt β B t / 2 ≤ ‖D.wave (reading z (β • energy h) (powM ρ z) f)
        (energy h) (letter F x a) t‖) :
    B^s⁻¹ * ε ≤ unitPrice b β c R s * exp (decay*|v|) * lineCost c β (energy h) F ρ := by
  let H := energy h
  let z := vertical s v
  let g := normalize (D.wave (reading z (β • H) (powM ρ z) f) H (letter F x a)) t (sizeAt β B t)
  have hz : |(vertical s v).re| ≤ s₀ b := by rw [vertical_re,abs_of_pos hs];exact hs''
  have hg : g ∈ family (smoothCost b β) := normalize_wave hh hz hB ht hb x a hf t hp
  have hg' := (family_equicont (g := fun _ : Unit => g) (fun _ => hg)).continuous ()
  have hq := mul_pos (unitPrice_pos b hb c hr hs) (exp_pos (decay*|v|))
  apply density_pay (energy_hermitian h) hb c F x a ρ
    (mul_nonneg (Real.rpow_nonneg hB.le _) he.le) hq.le
  intro l hl J hi
  apply (mul_le_mul_of_nonneg_left (hd g hg _ (hc l hl).2.2) (Real.rpow_nonneg hB.le _)).trans
  apply bound_shift hi (fun r => integral_nonneg fun y => density_nn hb H J ρ y r)
    t (offset l c) hq.le
    ((scan_cont (precision_pos c) hg' hg.1 (bareCenter β l c)).norm.rpow_const
      (fun _ => Or.inr (inv_pos.mpr hs).le))
  exact fun _ hu => scan_payment (ρ := ρ) hh hb hr hc hs hs' F x a hf v t hB hl hu

def Recovery (b : Bounds) (β : ℝ) (c : Convention) (s C : ℝ) : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] (d : Sites S) (h : Interaction d), Bounded b β h →
    ∀ (κ : Type) [Fintype κ] [DecidableEq κ] [Nonempty κ] (F : Tests d)
      (ρ : Op (Config d × κ)) (v : ℝ), let z := vertical s v
    UniformTrack z β (energy h) (powM ρ z) F
      (C * exp (decay*|v| * s) * lineCost c β (energy h) F ρ ^ s)

theorem recovery (b : Bounds) {β : ℝ} (hb : 0 < β) (c : Convention)
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/4) (hs'' : s ≤ s₀ b) :
    ∃ C, 0 < C ∧ Recovery b β c s C := by
  obtain ⟨R,hr,hc⟩ := bare_calibrate c β
  obtain ⟨ε,hε,hd⟩ := observe_uniform (inv_pos.mpr hs) (precision c) (smoothCost b β) R
    (precision_pos c) (smoothCost_pos b hb).le
  let P := unitPrice b β c R s
  let C := (P / ε)^s
  have hP : 0 < P := unitPrice_pos b hb c hr hs
  have hC : 0 < C := Real.rpow_pos_of_pos (div_pos hP hε) _
  refine ⟨C,hC,?_⟩
  intro S _ _ d h hh κ _ _ _ F ρ v z
  have hz : z.re ∈ Icc (0:ℝ) (1/2) := by rw [show z.re = s from vertical_re _ _];constructor <;> linarith
  obtain ⟨B,hB,ht,hpeak⟩ := track_peak hh hb hz (powM ρ z) F
  let E := lineCost c β (energy h) F ρ
  have hE : 0 ≤ E := lineCost_nn (energy_hermitian h) hb c F ρ
  have h : B ≤ C * exp (decay*|v| * s) * E^s := by
    rcases hB.eq_or_lt with hz'|hz'
    · rw [← hz'];exact mul_nonneg (mul_pos hC (exp_pos _)).le (Real.rpow_nonneg hE _)
    obtain ⟨x,a,f,t,hf,hp⟩ := hpeak hz'
    have hl := pay_peak hh hb hr hc hs hs' hs'' hε hd F ρ v hz' ht x a hf t hp
    have h1 : B^s⁻¹ ≤ P / ε * exp (decay*|v|) * E := by
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hε]; exact hl
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hB _) h1 hs.le
    rwa [← Real.rpow_mul hB,inv_mul_cancel₀ hs.ne',Real.rpow_one,
      Real.mul_rpow (mul_pos (div_pos hP hε) (exp_pos _)).le hE,
      Real.mul_rpow (div_pos hP hε).le (exp_pos _).le,← Real.exp_mul] at h2
  intro t x a
  exact track_mono (ht t x a) (mul_le_mul_of_nonneg_right h (exp_pos _).le)

end TwoD.D
