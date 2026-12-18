import LaneD.TrackLocal
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

def reading (z : ℂ) (K : Op ι) (Q : Op (ι × κ)) (f : ℂ → Op (ι × κ)) : Op ι →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => trace (f z * liftedErr z K Q A)
    map_add' := by intros; simp only [map_add,mul_add,trace_add]
    map_smul' := by intros; simp only [map_smul,mul_smul_comm,trace_smul,RingHom.id_apply] }

theorem reading_eq (z : ℂ) (K : Op ι) (ρ : Op (ι × κ)) (f : ℂ → Op (ι × κ)) (X : Op ι) :
    reading z K (powM ρ z) f X = trace (f z * powerError (B.liftR κ K) ρ (B.liftR κ X) z) := rfl

def wave (R : Op ι →L[ℂ] ℂ) (H A : Op ι) (t : ℝ) := R (turn H t A)

theorem wave_deriv {H : Op ι} (hh : H.IsHermitian) (R : Op ι →L[ℂ] ℂ) (A : Op ι) (t : ℝ) :
    HasDerivAt (wave R H A) (Complex.I * wave R H (bracket H A) t) t := by
  have he := (hasDerivAt_const t (R.restrictScalars ℝ)).clm_apply (turn_deriv hh A t)
  simpa [wave] using! he

variable {b : Bounds} {β : ℝ} {h : Interaction d} {z : ℂ} {F : Tests d}
  {Q : Op (Config d × κ)} {f : ℂ → Op (Config d × κ)}

theorem wave_speed (hh : Bounded b β h) (hz : |z.re| ≤ s₀ b) {t M : ℝ} (hm : 0 ≤ M)
    (he : AllTracked z (β • energy h) (energy h) Q F t M) (hb : 0 < β)
    (x : S) (a : Labels d x) (hf : DualTest f) :
    let H := energy h
    let g := wave (reading z (β • H) Q f) H (letter F x a)
    ‖g t‖ + ‖deriv g t‖ ≤ (1+speed b/β)*M := by
  intro H g
  have h0 := he x a f hf
  have h1 := track_local hh hz hm he x a f hf
  have hk : H.IsHermitian := energy_hermitian h
  have hs : bracket (β • H) (letter F x a) = β • bracket H (letter F x a) := by
    rw [bracket,bracket,smul_mul_assoc,mul_smul_comm,smul_sub]
  change ‖reading z (β • H) Q f (turn H t (bracket (β • H) (letter F x a)))‖ ≤ _ at h1
  rw [hs,turn_real hk,← Complex.coe_smul β (turn H t (bracket H (letter F x a))),map_smul,
    norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb] at h1
  unfold g
  rw [(wave_deriv hk _ _ t).deriv,norm_mul,Complex.norm_I,one_mul,add_mul,one_mul]
  refine add_le_add h0 ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ hb,mul_comm]
  exact h1

def UniformTrack (z : ℂ) (β : ℝ) (H : Alg d) (Q : Op (Config d × κ))
    (F : Tests d) (B : ℝ) : Prop :=
  ∀ t, AllTracked z (β • H) H Q F t (sizeAt β B t)

theorem normalize_wave (hh : Bounded b β h) (hz : |z.re| ≤ s₀ b) {B : ℝ} (hB : 0 < B)
    (he : UniformTrack z β (energy h) Q F B) (hb : 0 < β)
    (x : S) (a : Labels d x) (hf : DualTest f) (t : ℝ) :
    let H := energy h
    let g := wave (reading z (β • H) Q f) H (letter F x a)
    sizeAt β B t / 2 ≤ ‖g t‖ → normalize g t (sizeAt β B t) ∈ family (smoothCost b β) :=
  normalize_mem hb hB (add_nonneg one_pos.le (div_nonneg (speed_nn b) hb.le)) _
    (fun t => (wave_deriv (energy_hermitian h) _ _ t).differentiableAt)
    (fun t => wave_speed hh hz (sizeAt_pos hB β t).le (he t) hb x a hf) t

open Real

def tracks (z : ℂ) (β : ℝ) (H : Alg d) (Q : Op (Config d × κ)) (F : Tests d) : Set ℝ :=
  insert 0 {r | ∃ (x : S) (a : Labels d x) (f : ℂ → Op (Config d × κ)) (t : ℝ),
    DualTest f ∧ r = ‖wave (reading z (β • H) Q f) H (letter F x a) t‖ / exp (rateExp β * |t|)}

theorem tracks_bdd (hh : Bounded b β h) (hb : 0 < β) (hz : z.re ∈ Icc (0:ℝ) (1/2))
    (Q : Op (Config d × κ)) (F : Tests d) : BddAbove (tracks z β (energy h) Q F) := by
  let _ := config_ne d
  have hw := width_pos b
  refine ⟨(1+‖vecHS (ι := Config d × κ)‖) * (‖liftedErr z (β • energy h) Q‖ * width b),?_⟩
  rintro r (rfl|⟨x,a,f,t,hf,rfl⟩)
  · positivity
  apply (div_le_self (norm_nonneg _) (Real.one_le_exp_iff.mpr
    (mul_nonneg (rateExp_pos hb).le (abs_nonneg _)))).trans
  apply (dual_bound hf hz (liftedErr z (β • energy h) Q (turn (energy h) t (letter F x a)))).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply ((liftedErr z (β • energy h) Q).le_opNorm _).trans
  rw [turn_norm (energy_hermitian h)]
  exact mul_le_mul_of_nonneg_left (letter_norm hh F x a) (norm_nonneg _)

theorem track_peak (hh : Bounded b β h) (hb : 0 < β) (hz : z.re ∈ Icc (0:ℝ) (1/2))
    (Q : Op (Config d × κ)) (F : Tests d) :
    let H := energy h
    ∃ B, 0 ≤ B ∧ UniformTrack z β H Q F B ∧
    (0 < B → ∃ (x : S) (a : Labels d x) (f : ℂ → Op (Config d × κ)) (t : ℝ),
      DualTest f ∧ sizeAt β B t / 2 ≤ ‖wave (reading z (β • H) Q f) H (letter F x a) t‖) := by
  intro H
  have hd := tracks_bdd hh hb hz Q F
  let B := sSup (tracks z β H Q F)
  have ht : (0:ℝ) ∈ tracks z β H Q F := Or.inl rfl
  refine ⟨B,le_csSup hd ht,?_,fun hB => ?_⟩
  · intro t x a f hf
    have hr : ‖wave (reading z (β • H) Q f) H (letter F x a) t‖ / exp (rateExp β * |t|) ∈
        tracks z β H Q F := Or.inr ⟨x,a,f,t,hf,rfl⟩
    exact (div_le_iff₀ (exp_pos _)).mp (le_csSup hd hr)
  obtain ⟨r,hr,hgt⟩ := exists_lt_of_lt_csSup (show (tracks z β H Q F).Nonempty from ⟨0,ht⟩)
    (show B/2 < sSup (tracks z β H Q F) from half_lt_self hB)
  rcases hr with rfl|⟨x,a,f,t,hf,rfl⟩
  · linarith
  refine ⟨x,a,f,t,hf,?_⟩
  rw [sizeAt,mul_div_right_comm]
  exact ((lt_div_iff₀ (exp_pos _)).mp hgt).le

end TwoD.D
