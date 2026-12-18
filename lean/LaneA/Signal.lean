import LaneA.Control
import LaneA.Uniform
import Mathlib.Analysis.Normed.Module.HahnBanach
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.A
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 160000


theorem turn_deriv {H : Op ι} (hh : H.IsHermitian) (A : Op ι) (t : ℝ) :
    HasDerivAt (fun u => turn H u A) (Complex.I • turn H t (bracket H A)) t := by
  let P := Complex.I • H
  have hp (u : ℝ) : ce H (Complex.I*u) = NormedSpace.exp (u • P) := by
    rw [ce,mul_comm,mul_smul,Complex.coe_smul]
  have hm (u : ℝ) : ce H (-(Complex.I*u)) = NormedSpace.exp (u • (-P)) := by
    rw [ce,mul_comm,neg_smul,mul_smul,Complex.coe_smul,smul_neg]
  simp only [turn_eq hh,move,hp,hm]
  have h := ((hasDerivAt_exp_smul_const P t).mul_const A).mul
    (hasDerivAt_exp_smul_const' (-P) t)
  convert h using 1
  simp only [bracket,add_mul,mul_add,P,mul_neg,neg_mul,mul_smul_comm,smul_mul_assoc,mul_assoc,
    smul_add,smul_neg,sub_eq_add_neg]

theorem turn_add {H : Op ι} (hh : H.IsHermitian) (A : Op ι) (t u : ℝ) :
    turn H (t+u) A = turn H t (turn H u A) := by
  simp only [turn_eq hh,Complex.ofReal_add,mul_add,move_add]

theorem turn_real {H : Op ι} (hh : H.IsHermitian) (A : Op ι) (t r : ℝ) :
    turn H t (r • A) = r • turn H t A := by
  rw [← Complex.coe_smul,turn_eq hh,turn_eq hh,move_scale,Complex.coe_smul]

def readMap (K X U V : Op ι) : Op ι →L[ℂ] EuclideanSpace ℂ (ι × ι) :=
  (liftK K).comp (LinearMap.toContinuousLinearMap {
    toFun := fun A => U * bracket A X * V
    map_add' := by
      intros
      simp only [bracket,add_mul,mul_add,mul_sub,sub_mul]
      abel
    map_smul' := by
      intros
      simp only [bracket,smul_mul_assoc,mul_smul_comm,← smul_sub,RingHom.id_apply]
  })

abbrev Proj (ι : Type) [Fintype ι] := EuclideanSpace ℂ (ι × ι) →L[ℂ] ℂ

def signal (K H A X U V : Op ι) (P : Proj ι) (t : ℝ) := P (readMap K X U V (turn H t A))

theorem signal_deriv {H : Op ι} (hh : H.IsHermitian) (K A X U V : Op ι) (P : Proj ι) (t : ℝ) :
    HasDerivAt (signal K H A X U V P) (Complex.I * signal K H (bracket H A) X U V P t) t := by
  have he := (hasDerivAt_const t ((P.comp (readMap K X U V)).restrictScalars ℝ)).clm_apply (turn_deriv hh A t)
  simpa [signal] using! he

theorem proj_norm {P : Proj ι} (hp : ‖P‖ ≤ 1) (A : EuclideanSpace ℂ (ι × ι)) :
    ‖P A‖ ≤ ‖A‖ := (P.le_of_opNorm_le hp _).trans (one_mul _).le

theorem good_signal {b : Bounds} {K H A X : Op ι} {t M : ℝ} (ha : Good b K X (turn H t A) M)
    {U V : Op ι} (hu : Wing K (-(s₀ b/2)) U 1) (hv : Wing K (s₀ b/2) V 1)
    {P : Proj ι} (hp : ‖P‖ ≤ 1) : ‖signal K H A X U V P t‖ ≤ M :=
  (proj_norm hp _).trans (ha U V hu hv)

theorem signal_speed {b : Bounds} {β : ℝ} {h : Interaction d} (hh : Bounded b β h)
    {F : Tests d} {X : Alg d} {t M : ℝ} (hm : 0 ≤ M)
    (he : Each b (β • energy h) (energy h) X F t M) (hb : 0 < β)
    (x : S) (a : Labels d x) {U V : Alg d}
    (hu : Wing (β • energy h) (-(s₀ b/2)) U 1) (hv : Wing (β • energy h) (s₀ b/2) V 1)
    {P : Proj (Config d)} (hp : ‖P‖ ≤ 1) :
    let H := energy h
    let g := signal (β • H) H (letter F x a) X U V P
    ‖g t‖ + ‖deriv g t‖ ≤ (1+speed b/β)*M := by
  intro H g
  have h0 := good_signal (he x a) hu hv hp
  have h1 := good_signal (good_local hh hm he x a) hu hv hp
  have hk : H.IsHermitian := energy_hermitian h
  have hs : bracket (β • H) (letter F x a) = β • bracket H (letter F x a) := by
    rw [bracket,bracket,smul_mul_assoc,mul_smul_comm,smul_sub]
  change ‖signal (β • H) H (bracket (β • H) (letter F x a)) X U V P t‖ ≤ _ at h1
  rw [hs,signal,turn_real hk,← Complex.coe_smul β (turn H t (bracket H (letter F x a))),map_smul,map_smul,norm_smul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb] at h1
  unfold g
  rw [(signal_deriv hk (β • H) (letter F x a) X U V P t).deriv,norm_mul,Complex.norm_I,
    one_mul,add_mul,one_mul]
  refine add_le_add h0 ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ hb,mul_comm]
  exact h1

def rateExp (β : ℝ) := 2*Real.pi/β

theorem rateExp_pos {β : ℝ} (hb : 0 < β) : 0 < rateExp β := by unfold rateExp;positivity

def sizeAt (β B t : ℝ) := B * Real.exp (rateExp β * |t|)

theorem sizeAt_pos {B : ℝ} (hb : 0 < B) (β t : ℝ) : 0 < sizeAt β B t :=
  mul_pos hb (Real.exp_pos _)

theorem sizeAt_add {β : ℝ} (hb : 0 < β) {B : ℝ} (hB : 0 ≤ B) (t u : ℝ) :
    sizeAt β B (t+u) ≤ sizeAt β B t * Real.exp (rateExp β * |u|) := by
  rw [sizeAt,sizeAt,mul_assoc,← Real.exp_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (abs_add_le _ _) (rateExp_pos hb).le)) hB

open Real

def normalize (g : ℝ → ℂ) (t M x : ℝ) := g (t+x) / (M:ℂ)
def smoothCost (b : Bounds) (β : ℝ) := 1 + speed b / β + rateExp β

theorem smoothCost_pos (b : Bounds) {β : ℝ} (hb : 0 < β) : 0 < smoothCost b β :=
  add_pos (add_pos_of_pos_of_nonneg one_pos (div_nonneg (speed_nn _) hb.le)) (rateExp_pos hb)

theorem normalize_mem {β B : ℝ} (hb : 0 < β) (hB : 0 < B) {C : ℝ} (hc : 0 ≤ C)
    (g : ℝ → ℂ) (hd : Differentiable ℝ g) (hg : ∀ t, ‖g t‖ + ‖deriv g t‖ ≤ C * sizeAt β B t)
    (t : ℝ) (ht : sizeAt β B t / 2 ≤ ‖g t‖) :
    normalize g t (sizeAt β B t) ∈ family (C + rateExp β) := by
  let M := sizeAt β B t
  have hm : 0 < M := sizeAt_pos hB _ _
  have he (x : ℝ) : HasDerivAt (normalize g t M)
      (deriv g (t+x) / (M:ℂ)) x := by
    have h := (hd (t+x)).hasDerivAt.scomp x ((hasDerivAt_id' x).const_add t)
    unfold normalize
    simpa only [Function.comp_def,one_smul,normalize] using! h.div_const (M:ℂ)
  have hk := rateExp_pos hb
  refine family_of_deriv (add_nonneg hc hk.le) (fun x => (he x).differentiableAt) ?_ ?_
  · intro x
    change ‖normalize g t M x‖ + ‖deriv (normalize g t M) x‖ ≤ _
    rw [(he x).deriv,normalize,norm_div,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hm,← add_div,div_le_iff₀ hm]
    apply (hg (t+x)).trans
    calc
      _ ≤ C * (M * exp (rateExp β * |x|)) := mul_le_mul_of_nonneg_left (sizeAt_add hb hB.le t x) hc
      _ = C * exp (rateExp β * |x|) * M := by ring
      _ ≤ _ := by
        have h1 : C ≤ C + rateExp β := le_add_of_nonneg_right hk.le
        have h2 : rateExp β ≤ C + rateExp β := le_add_of_nonneg_left hc
        gcongr
  · change 1/2 ≤ ‖normalize g t M 0‖
    rw [normalize,add_zero,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm,le_div_iff₀ hm]
    unfold M
    linarith

def BoundsAll (b : Bounds) (β : ℝ) (H X : Alg d) (F : Tests d) (B : ℝ) : Prop :=
  ∀ t, Each b (β • H) H X F t (sizeAt β B t)

theorem normalize_signal {b : Bounds} {β : ℝ} {h : Interaction d} (hh : Bounded b β h)
    {F : Tests d} {X : Alg d} {B : ℝ} (hB : 0 < B)
    (he : BoundsAll b β (energy h) X F B) (hb : 0 < β)
    (x : S) (a : Labels d x) {U V : Alg d}
    (hu : Wing (β • energy h) (-(s₀ b/2)) U 1) (hv : Wing (β • energy h) (s₀ b/2) V 1)
    {P : Proj (Config d)} (hp : ‖P‖ ≤ 1) (t : ℝ) :
    let H := energy h
    let g := signal (β • H) H (letter F x a) X U V P
    sizeAt β B t / 2 ≤ ‖g t‖ → normalize g t (sizeAt β B t) ∈ family (smoothCost b β) :=
  normalize_mem hb hB (add_nonneg one_pos.le (div_nonneg (speed_nn b) hb.le)) _
    (fun t => (signal_deriv (energy_hermitian h) _ _ _ _ _ _ t).differentiableAt)
    (fun t => signal_speed hh (sizeAt_pos hB β t).le (he t) hb x a hu hv hp) t


def samples (b : Bounds) (β : ℝ) (H X : Alg d) (F : Tests d) : Set ℝ :=
  insert 0 {r | ∃ (x : S) (a : Labels d x) (U V : Alg d) (t : ℝ),
    Wing (β • H) (-(s₀ b/2)) U 1 ∧ Wing (β • H) (s₀ b/2) V 1 ∧
    r = ‖readMap (β • H) X U V (turn H t (letter F x a))‖ / exp (rateExp β * |t|)}

theorem records_bdd {b : Bounds} {β : ℝ} {h : Interaction d} (hh : Bounded b β h) (hb : 0 < β)
    (X : Alg d) (F : Tests d) : BddAbove (samples b β (energy h) X F) := by
  let _ := config_ne d
  have hk := energy_hermitian h
  have hw := width_pos b
  refine ⟨2 * width b * ‖X‖,?_⟩
  rintro r (rfl|⟨x,a,U,V,t,hu,hv,rfl⟩)
  · positivity
  apply (div_le_self (norm_nonneg _) (Real.one_le_exp_iff.mpr
    (mul_nonneg (rateExp_pos hb).le (abs_nonneg _)))).trans
  apply (liftK_le (scaled_herm hk β) _).trans
  apply (norm_mul_le _ _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) hv.1).trans
  apply (norm_mul_le _ _).trans
  apply (mul_le_of_le_one_left (norm_nonneg _) hu.1).trans
  apply (bracket_norm _ X).trans
  rw [turn_norm hk]
  have := letter_norm hh F x a
  gcongr

theorem peak {b : Bounds} {β : ℝ} {h : Interaction d} (hh : Bounded b β h) (hb : 0 < β)
    (X : Alg d) (F : Tests d) :
    let H := energy h
    let K := β • H
    ∃ B, 0 ≤ B ∧ BoundsAll b β H X F B ∧
    (0 < B → ∃ (x : S) (a : Labels d x) (U V : Alg d) (P : Proj (Config d)) (t : ℝ),
      Wing K (-(s₀ b/2)) U 1 ∧ Wing K (s₀ b/2) V 1 ∧ ‖P‖ ≤ 1 ∧
      sizeAt β B t / 2 ≤ ‖signal K H (letter F x a) X U V P t‖) := by
  intro H K
  have hd := records_bdd hh hb X F
  let B := sSup (samples b β H X F)
  have hz : (0:ℝ) ∈ samples b β H X F := Or.inl rfl
  refine ⟨B,le_csSup hd hz,?_,fun hB => ?_⟩
  · intro t x a U V hu hv
    have hr : ‖readMap K X U V (turn H t (letter F x a))‖ / exp (rateExp β * |t|) ∈
        samples b β H X F := Or.inr ⟨x,a,U,V,t,hu,hv,rfl⟩
    exact (div_le_iff₀ (exp_pos _)).mp (le_csSup hd hr)
  obtain ⟨r,hr,hgt⟩ := exists_lt_of_lt_csSup (show (samples b β H X F).Nonempty from ⟨0,hz⟩)
    (show B/2 < sSup (samples b β H X F) from half_lt_self hB)
  rcases hr with rfl|⟨x,a,U,V,t,hu,hv,rfl⟩
  · linarith
  obtain ⟨P,hp,he⟩ := exists_dual_vector'' ℂ
    (readMap K X U V (turn H t (letter F x a)))
  refine ⟨x,a,U,V,P,t,hu,hv,hp,?_⟩
  rw [signal,he]
  change sizeAt β B t / 2 ≤ ‖(↑‖readMap K X U V (turn H t (letter F x a))‖ : ℂ)‖
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),sizeAt,
    mul_div_right_comm]
  exact ((lt_div_iff₀ (exp_pos _)).mp hgt).le

end TwoD.A
