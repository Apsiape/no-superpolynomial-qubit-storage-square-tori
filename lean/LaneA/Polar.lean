import LaneA.Balance
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.A
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 220000


theorem modes_add {f g : ℂ → Op ι} (hf : Modes f) (hg : Modes g) :
    Modes (fun z => f z + g z) := by
  obtain ⟨I,hI,u,A,hA⟩ := hf
  obtain ⟨J,hJ,v,B,hB⟩ := hg
  refine ⟨I ⊕ J,inferInstance,Sum.elim u v,Sum.elim A B,fun z => ?_⟩
  simp only [hA,hB,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

theorem modes_sub {f g : ℂ → Op ι} (hf : Modes f) (hg : Modes g) :
    Modes (fun z => f z - g z) := by
  have hg' := modes_lin (-LinearMap.id : Op ι →ₗ[ℂ] Op ι) hg
  simpa only [LinearMap.neg_apply,LinearMap.id_apply,sub_eq_add_neg] using modes_add hf hg'

def weightedLoss (β : ℝ) (H J : Op ι) := G β H * lossL β H (Jᴴ * J)

def matrixMode (β : ℝ) (H J Y : Op ι) (z : ℂ) :=
  let W := G β H
  let A := move H z (weightedLoss β H J)
  A * Y * W + W * Y * A - W * move H z Jᴴ * Y * move H z J * W

def pairedMode (β : ℝ) (H J X Y : Op ι) (z : ℂ) := trace (Xᴴ * matrixMode β H J Y z)

theorem paired_modes {H : Op ι} (hh : H.IsHermitian) (β : ℝ) (J X Y : Op ι) :
    Modes (pairedMode β H J X Y) := by
  have ha := modes_move hh (weightedLoss β H J)
  have hw := modes_const (G β H)
  have hy := modes_const Y
  exact modes_trace (modes_mul (modes_const Xᴴ)
    (modes_sub (modes_add (modes_mul (modes_mul ha hy) hw) (modes_mul (modes_mul hw hy) ha))
      (modes_mul (modes_mul (modes_mul (modes_mul hw (modes_move hh Jᴴ)) hy)
        (modes_move hh J)) hw)))

def mixed (W R Y : Op ι) :=
  Rᴴ * W * R * Y * W + W * Y * (Rᴴ * W * R) - (Rᴴ * W * Y * R * W + W * Rᴴ * Y * W * R)

theorem mixed_line {H : Op ι} (hh : H.IsHermitian) (β : ℝ) (J Y : Op ι) (t : ℝ) :
    matrixMode β H J Y (Complex.I*t + quarter β) +
      matrixMode β H J Y (Complex.I*t - quarter β) =
      mixed (G β H) (turn H t (tilt β H J)) Y := by
  let z := Complex.I*t
  let q := quarter β
  let W := G β H
  let T := turn H t (tilt β H J)
  have ht : T = move H (z+q) J := by
    rw [move_add]; exact (turn_eq hh _ _).trans (congrArg _ (move_real H (β/4) J).symm)
  have hr : Tᴴ = move H (z-q) Jᴴ := by
    rw [ht,move_star hh]
    simp [q,z,quarter,sub_eq_add_neg,neg_mul,add_comm]
  have hl : move H (z+q) (weightedLoss β H J) + move H (z-q) (weightedLoss β H J) =
      Tᴴ * W * T := by
    have h := congrArg (move H z) (jump_plus hh β J)
    rw [move_sum,← move_add,← move_add] at h
    conv_rhs at h => rw [move_mul,move_mul,move_G]
    rw [show z-q=z+(-q) by ring,show Tᴴ = move H z (tilt β H J)ᴴ from turn_star hh _ _ |>.trans
      (turn_eq hh _ _),show T = move H z (tilt β H J) from turn_eq hh _ _]
    exact h
  have e (A : Op ι) : W * move H (z+q) A = move H (z-q) A * W := by
    rw [add_comm,move_add,sub_eq_add_neg,add_comm z,move_add]
    exact conj_shift H β _
  have he : W * move H (z+q) Jᴴ = Tᴴ * W := by rw [hr]; exact e _
  have he' : move H (z-q) J * W = W * T := by rw [ht]; exact (e _).symm
  change matrixMode β H J Y (z+q) + matrixMode β H J Y (z-q) = mixed W T Y
  unfold matrixMode
  dsimp only
  unfold mixed
  unfold W at *
  rw [he,← ht,← hr,mul_assoc (G β H*Tᴴ*Y),he',← hl]
  simp only [add_mul,mul_add,mul_assoc]
  abel


def blend (W X Y R : Op ι) := trace (Xᴴ * mixed W R Y)

theorem blend_int {H : Op ι} (hh : H.IsHermitian) {β : ℝ} (hb : 0 < β)
    (J X Y : Op ι) :
    let g (t : ℝ) := (kernel β t : ℂ) * blend (G β H) X Y (turn H t (tilt β H J))
    Integrable g ∧ (∫ t, g t) = pairedMode β H J X Y 0 := by
  have hg := shift_eval hb (paired_modes hh β J X Y)
  dsimp only [pairedMode] at hg
  simp_rw [← trace_add,← mul_add,mixed_line hh] at hg
  exact hg

theorem blend_phase (W X Y R : Op ι) (c : ℂ) (hc : ‖c‖ = 1) :
    blend W X Y (c • R) = blend W X Y R := by
  have h : star c * c = 1 := by rw [Complex.star_def,Complex.conj_mul',hc]; norm_num
  rw [mul_comm] at h
  simp only [blend,mixed,conjTranspose_smul,smul_mul_assoc,mul_smul_comm,smul_smul,h,one_smul]

def polarTerm (W X Y R : Op ι) := kms W (bracket R X) (bracket R Y)

theorem polar_pair (W X Y R : Op ι) :
    polarTerm W X Y R + polarTerm W X Y Rᴴ =
      blend W X Y R + blend W X Y Rᴴ := by
  have he (J : Op ι) : polarTerm W X Y J =
      trace (Xᴴ * (Jᴴ*W*J*Y*W - Jᴴ*W*Y*J*W - W*J*Y*W*Jᴴ + W*Y*J*W*Jᴴ)) := by
    rw [polarTerm,kms,bracket,bracket,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul]
    simp only [mul_sub,sub_mul,mul_add,trace_sub,trace_add]
    have h1 (A : Op ι) : trace (W * (Xᴴ * Jᴴ) * W * A) =
        trace (Xᴴ * Jᴴ * W * A * W) := by
      rw [trace_mul_comm _ W]
      simp only [mul_assoc]
    have h2 (A : Op ι) : trace (W * (Jᴴ * Xᴴ) * W * A) =
        trace (Xᴴ * W * A * W * Jᴴ) := by
      rw [← mul_assoc W Jᴴ,mul_assoc _ W Jᴴ,
        trace_mul_comm _ (W*Jᴴ)]
      simp only [mul_assoc]
    rw [h1,h1,h2,h2]
    simp only [mul_assoc]
    abel
  simp only [he,blend,mixed,conjTranspose_conjTranspose,mul_sub,mul_add,
    trace_sub,trace_add,mul_assoc]
  abel

theorem polar_phase (W X Y R : Op ι) (c : ℂ) (hc : ‖c‖ = 1) :
    polarTerm W X Y (c • R) = polarTerm W X Y R := by
  have h : star c * c = 1 := by rw [Complex.star_def,Complex.conj_mul',hc]; norm_num
  rw [mul_comm] at h
  simp only [polarTerm,kms,bracket,smul_mul_assoc,mul_smul_comm,← smul_sub,conjTranspose_smul,
    smul_smul,h,one_smul]


theorem modes_int {β : ℝ} (hb : 0 < β) {f : ℂ → ℂ} (hf : Modes f) :
    Integrable (fun t : ℝ => (kernel β t : ℂ) * f (Complex.I*t)) := by
  obtain ⟨I,hI,w,A,hA⟩ := hf
  simp only [hA,smul_eq_mul,Finset.mul_sum,← mul_assoc]
  exact integrable_finsetSum _ (fun i _ => (line_int hb (w i)).mul_const _)

theorem polar_int {H : Op ι} (hh : H.IsHermitian) {β : ℝ} (hb : 0 < β)
    (W X Y J : Op ι) :
    Integrable (fun t : ℝ => (kernel β t : ℂ) * polarTerm W X Y (turn H t J)) := by
  have h1 := modes_move hh Jᴴ
  have h2 := modes_move hh J
  have h3 := modes_sub (modes_mul (modes_const Xᴴ) h1) (modes_mul h1 (modes_const Xᴴ))
  have h4 := modes_sub (modes_mul h2 (modes_const Y)) (modes_mul (modes_const Y) h2)
  have h5 := modes_trace (modes_mul (modes_mul (modes_mul (modes_const W) h3) (modes_const W)) h4)
  simp only [polarTerm,kms,bracket,conjTranspose_sub,conjTranspose_mul,turn_star hh]
  simp only [turn_eq hh]
  exact modes_int hb h5


def pIntegral (β : ℝ) (H J X Y : Op ι) :=
  ∫ t : ℝ, (kernel β t : ℂ) * polarTerm (G β H) X Y (turn H t (tilt β H J))

theorem pIntegral_pair {H A : Op ι} (hh : H.IsHermitian) (ha : A.IsHermitian)
    {β : ℝ} (hb : 0 < β) (c : Convention) (z : ℝ) (X Y : Op ι) :
    let J := jump c β z H A
    let K := jump c β (reflectFreq β c z) H A
    pIntegral β H J X Y + pIntegral β H K X Y =
      pairedMode β H J X Y 0 + pairedMode β H K X Y 0 := by
  intro J K
  obtain ⟨hi,he⟩ := blend_int hh hb J X Y
  obtain ⟨hi',he'⟩ := blend_int hh hb K X Y
  rw [pIntegral,pIntegral,← he,← he',← integral_add hi hi',
    ← integral_add (polar_int hh hb _ _ _ _) (polar_int hh hb _ _ _ _)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have h : turn H t (tilt β H K) = phase c • (turn H t (tilt β H J))ᴴ :=
    rotated_flip hh ha c β z t
  dsimp only
  rw [h,polar_phase _ _ _ _ _ (phase_norm c),blend_phase _ _ _ _ _ (phase_norm c),
    ← mul_add,← mul_add,polar_pair]

theorem kms_conj {W : Op ι} (hw : W.IsHermitian) (X Y : Op ι) :
    star (kms W X Y) = kms W Y X := by
  rw [kms,kms,← trace_conjTranspose,conjTranspose_mul,conjTranspose_mul,conjTranspose_mul,
    hw.eq,conjTranspose_conjTranspose]
  simp only [mul_assoc]
  rw [trace_mul_comm W]
  simp only [mul_assoc]

theorem pIntegral_conj {H : Op ι} (hh : H.IsHermitian) (β : ℝ) (J X Y : Op ι) :
    star (pIntegral β H J X Y) = pIntegral β H J Y X := by
  have hw : (G β H).IsHermitian :=
    (boltz_herm hh _).smul (by simp [IsSelfAdjoint])
  rw [pIntegral,pIntegral,Complex.star_def,← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [map_mul,Complex.conj_ofReal,← Complex.star_def,polarTerm,kms_conj hw]
  rfl

end TwoD.A
