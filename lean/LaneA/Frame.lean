import LaneA.Observe
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.A
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 180000


def selfRe (Z : Op ι) := (2:ℂ)⁻¹ • (Z + Zᴴ)
def selfIm (Z : Op ι) := (-Complex.I / 2) • (Z - Zᴴ)

theorem frame_scalar {l : Letters d} {f : ℝ} (hf : Frame f l) (F : Tests d) (x : S)
    (Z : Op (Local d x)) (hz : trace Z = 0) :
    f * (∑ a, ‖trace (F.F x a * Z)‖^2) ≤ ∑ j, ‖trace (l.A x j * Z)‖^2 := by
  have aux (T : Op (Local d x)) (ht : T.IsHermitian) (htz : trace T = 0) :
      f * (∑ a, ‖trace (F.F x a * T)‖^2) ≤ ∑ j, ‖trace (l.A x j * T)‖^2 := by
    rw [← trace_parseval,hsSq,ht.eq]
    exact hf x T ht htz
  have hr : (selfRe Z).IsHermitian := by
    simp [IsHermitian,selfRe,add_comm]
  have hi : (selfIm Z).IsHermitian := by
    rw [IsHermitian,selfIm,conjTranspose_smul,conjTranspose_sub,conjTranspose_conjTranspose,
      ← neg_sub,smul_neg,← neg_smul]
    simp [neg_div]
  have hrz : trace (selfRe Z) = 0 := by simp [selfRe,hz]
  have hiz : trace (selfIm Z) = 0 := by simp [selfIm,hz]
  have split (A : Op (Local d x)) (ha : A.IsHermitian) :
      ‖trace (A * Z)‖^2 = ‖trace (A * selfRe Z)‖^2 + ‖trace (A * selfIm Z)‖^2 := by
    have he : trace (A*Zᴴ) = star (trace (A*Z)) := by
      rw [← trace_conjTranspose,conjTranspose_mul,ha.eq,trace_mul_comm]
    simp only [selfRe,selfIm,mul_smul_comm,mul_add,mul_sub,trace_smul,trace_add,trace_sub,he,
      smul_eq_mul,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.star_def]
    simp
    ring
  simp_rw [split _ (F.herm x _),split _ (l.herm x _),Finset.sum_add_distrib,mul_add]
  exact add_le_add (aux _ hr hrz) (aux _ hi hiz)

theorem frame_hs {l : Letters d} {f : ℝ} (hf : Frame f l) (F : Tests d) (x : S)
    (u : Op (Local d x) →ₗ[ℂ] Op ι) (hu : u 1 = 0) :
    f * ∑ a, hsSq (u (F.F x a)) ≤ ∑ j, hsSq (u (l.A x j)) := by
  simp only [hs_entries]
  rw [Finset.sum_comm,Finset.sum_comm (f := fun a j => ∑ i, ‖u (l.A x a) i j‖ ^ 2),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.sum_comm,Finset.sum_comm (f := fun a i => ‖u (l.A x a) i j‖ ^ 2),Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let v : Op (Local d x) →ₗ[ℂ] ℂ :=
    { toFun := fun A => u A i j
      map_add' := by intros; rw [map_add]; rfl
      map_smul' := by intros; rw [map_smul]; rfl }
  obtain ⟨Z,hZ⟩ := trace_repr F x v
  have hz : trace Z = 0 := by rw [← one_mul Z,← hZ]; change u 1 i j = 0; rw [hu];rfl
  change f * (∑ a, ‖v (F.F x a)‖^2) ≤ ∑ a, ‖v (l.A x a)‖^2
  simp_rw [hZ]
  exact frame_scalar hf F x Z hz

theorem site_id (x : S) : site d x 1 = 1 := by
  ext i j
  have he : (∀ y, y ≠ x → i y = j y) ∧ i x = j x ↔ i = j := by
    constructor
    · rintro ⟨h,k⟩
      funext y
      by_cases e : y = x
      · rwa [e]
      exact h y e
    · rintro rfl; simp
  simp only [site,of_apply,Matrix.one_apply,← ite_and,he]

theorem calc_one {H : Op ι} (hh : H.IsHermitian) (f : ℝ → ℂ) :
    adCalc H f 1 = f 0 • 1 := by
  apply rotate_injective hh.eigenvectorUnitary
  ext i j
  rw [rotate_calc hh,map_smul,map_one,Matrix.smul_apply,Matrix.one_apply]
  split <;> simp_all only [sub_self,smul_eq_mul,mul_zero]


theorem frame_point {l : Letters d} {f : ℝ} (hf : Frame f l) (F : Tests d) (x : S)
    {H : Alg d} (hh : H.IsHermitian) (β z t : ℝ) (c : Convention) (X : Alg d) :
    let g (A : Op (Local d x)) := kernel β t *
      kmsNorm (G β H) (bracket (turn H t (hat c β z H (site d x A))) X)^2
    0 < β → f * (∑ a, g (F.F x a)) ≤ ∑ j, g (l.A x j) := by
  intro g hb
  let _ := config_ne d
  have hw := (G_pd hh β).posSemidef
  obtain ⟨A,hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hw.nonneg
  let p : Op (Local d x) →ₗ[ℂ] Alg d := (calcLin hh (fun w => multiplier β z w c)).comp (siteMap d x)
  let k := Complex.I*t + quarter β
  let u : Op (Local d x) →ₗ[ℂ] Alg d :=
    { toFun := fun B => A * bracket (move H k (p B)) X * Aᴴ
      map_add' := by
        intros
        simp only [map_add,move_sum,bracket,add_mul,mul_add,mul_sub,sub_mul]
        abel
      map_smul' := by
        intros
        simp only [map_smul,move_scale,bracket,RingHom.id_apply,smul_mul_assoc,mul_smul_comm,← smul_sub] }
  have hu : u 1 = 0 := by
    change A * bracket (move H k (adCalc H (fun w => multiplier β z w c) (site d x 1))) X * Aᴴ = 0
    rw [site_id,calc_one hh,move_scale]
    rw [move,mul_one,← ce_add,add_neg_cancel,ce_zero,bracket,smul_mul_assoc,mul_smul_comm,
      one_mul,mul_one,sub_self,mul_zero,zero_mul]
  have he (B : Op (Local d x)) : g B = kernel β t * hsSq (u B) := by
    unfold g
    rw [kms_sq hw,hA,star_eq_conjTranspose,kms_fact,turn_eq hh,hat,tilt,← move_real,← move_add]
    rfl
  simp only [he,← Finset.mul_sum]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (frame_hs hf F x u hu) (kernel_pos hb _).le

theorem lift_frame {I J : Type} [Fintype I] [Fintype J] {μ : Measure ℝ}
    (f : ℝ) (F : I → ℝ → ℝ) (L : J → ℝ → ℝ)
    (hi : ∀ i, Integrable (F i) μ) (hj : ∀ j, Integrable (L j) μ)
    (h : ∀ t, f * (∑ i, F i t) ≤ ∑ j, L j t) :
    f * (∑ i, ∫ t, F i t ∂μ) ≤ ∑ j, ∫ t, L j t ∂μ := by
  rw [← integral_finsetSum _ (fun i _ => hi i),← integral_finsetSum _ (fun j _ => hj j),
    ← integral_const_mul]
  exact integral_mono ((integrable_finsetSum _ (fun i _ => hi i)).const_mul f)
    (integrable_finsetSum _ (fun j _ => hj j)) h

theorem frame_form (c : Convention) (β : ℝ) (H : Alg d) (l : Letters d) (f : ℝ) (F : Tests d)
    (X : Alg d) (hb : 0 < β) (hh : H.IsHermitian) (hf : Frame f l) :
    f * D c β H (orthList F) X ≤ D c β H l X := by
  let _ := config_ne d
  rw [polarize _ _ _ _ _ hb hh,polarize _ _ _ _ _ hb hh,obsForm,obsForm,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  simp only [realAvg_eq]
  apply lift_frame
  · exact fun i => (obs_single hh (site_hermitian _ _ (F.herm x i)) hb c X).1
  · exact fun j => (obs_single hh (site_hermitian _ _ (l.herm x j)) hb c X).1
  intro z
  unfold observed
  apply lift_frame
  · exact fun _ => (obs_data hh hb _ _).1
  · exact fun _ => (obs_data hh hb _ _).1
  exact fun t => frame_point hf F x hh β z t c X hb

end TwoD.A
