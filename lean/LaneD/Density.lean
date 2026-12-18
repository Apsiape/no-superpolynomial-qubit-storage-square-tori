import LaneD.PayIntegral
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

open Real

def density (β : ℝ) (H J : Op ι) (ρ : Op (ι × κ)) (y r : ℝ) :=
  exp (-(π+1)*|y|) * (kernel β (r+β*y/2) *
    hs (powerError (liftR κ (β • H)) ρ (liftR κ (turn H r J)) (midZ y))^2)

theorem density_nn {β : ℝ} (hb : 0 < β) (H J : Op ι) (ρ : Op (ι × κ)) (y r : ℝ) :
    0 ≤ density β H J ρ y r :=
  mul_nonneg (exp_pos _).le (mul_nonneg (kernel_pos hb _).le (sq_nonneg _))

theorem density_cont {H : Op ι} (hh : H.IsHermitian) {β : ℝ} (hb : 0 < β) (c : Convention)
    (A : Op ι) (ρ : Op (ι × κ)) :
    Continuous (fun p : ℝ × ℝ × ℝ => density β H (jump c β p.2.1 H A) ρ p.1 p.2.2) := by
  let K := liftR κ (β • H)
  have hX : Continuous (fun p : ℝ × ℝ × ℝ => liftR κ (turn H p.2.2 (jump c β p.2.1 H A))) :=
    (liftC κ).continuous.comp (turn_cont hh (continuous_snd.comp continuous_snd)
      ((jump_cont hh β c A).comp (continuous_fst.comp continuous_snd)))
  have hZ := midZ_cont.comp (continuous_fst (Y := ℝ × ℝ))
  have hQ := (powM_diff ρ).continuous.comp hZ
  have hE := (hX.mul hQ).sub (hQ.mul ((((ce_diff K).continuous.comp hZ).mul hX).mul
    ((ce_diff K).continuous.comp hZ.neg)))
  simp only [density,← vecHS_norm]
  exact (by fun_prop : Continuous (fun p : ℝ × ℝ × ℝ => exp (-(π+1)*|p.1|))).mul
    (((kernel_cont hb).comp (show Continuous (fun p : ℝ × ℝ × ℝ => p.2.2+β*p.1/2)
      by fun_prop)).mul (((vecHS.continuous.comp hE).norm).pow 2))

theorem int_double_sum {α : Type} [MeasurableSpace α] {μ : Measure α}
    {f : κ → κ → α → ℝ} (hf : ∀ i j, Integrable (f i j) μ) (c : ℝ) :
    Integrable (fun x => c * ∑ i, ∑ j, f i j x) μ ∧
    (∫ x, c * ∑ i, ∑ j, f i j x ∂μ) = c * ∑ i, ∑ j, ∫ x, f i j x ∂μ := by
  have hi (i : κ) : Integrable (fun x => ∑ j, f i j x) μ :=
    integrable_finsetSum _ fun j _ => hf i j
  refine ⟨(integrable_finsetSum _ fun i _ => hi i).const_mul c,?_⟩
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i)]
  exact congrArg (c * ·) (Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hf i j)

theorem density_integral [Nonempty ι] [Nonempty κ] {H : Op ι} (hh : H.IsHermitian)
    {β : ℝ} (hb : 0 < β) (J : Op ι) (ρ : Op (ι × κ)) (y : ℝ) :
    Integrable (density β H J ρ y) ∧
    (∫ r, density β H J ρ y r) =
      (exp (-(π+1)*|y|) * (Fintype.card κ : ℝ)⁻¹) * ∑ i, ∑ j,
        observed β H J (block (kmsTest (thermalJoint κ β H) ρ (midZ y)) i j) := by
  let V := kmsTest (thermalJoint κ β H) ρ (midZ y)
  let f := fun i j r => kernel β r *
      kmsNorm (G β H) (bracket (turn H r (tilt β H J)) (block V i j))^2
  let C := exp (-(π+1)*|y|) * (Fintype.card κ : ℝ)⁻¹
  have he : density β H J ρ y = fun r => C * ∑ i, ∑ j, f i j (r+β*y/2) := by
    funext r
    simp only [density,joint_error hh,f,V,C,← Finset.mul_sum]
    ring
  have hi (i j : κ) : Integrable (f i j) := (obs_data hh hb J (block V i j)).1
  rw [he]
  have h := int_double_sum (fun i j => (hi i j).comp_add_right (β*y/2)) C
  refine ⟨h.1,h.2.trans ?_⟩
  simp only [integral_add_right_eq_self]
  rfl

theorem one_observation {c : Convention} {β : ℝ} (hb : 0 < β) {H : Alg d} (hh : H.IsHermitian)
    (F : Tests d) (X : Alg d) (x : S) (a : Labels d x) :
    (∫ z, observed β H (jump c β z H (letter F x a)) X ∂obsMeasure c) ≤
      D c β H (orthList F) X := by
  let _ := config_ne d
  let v (y : S) (j : Labels d y) (z : ℝ) := observed β H (jump c β z H (letter F y j)) X
  let r (y j) := ∫ z, v y j z ∂obsMeasure c
  have hr (y j) : 0 ≤ r y j := integral_nonneg fun _ => obs_nn hb _ _ _
  rw [polarize _ _ _ _ _ hb hh,obsForm]
  simp only [realAvg_eq]
  exact (Finset.single_le_sum (f := r x) (fun j _ => hr _ _) (Finset.mem_univ a)).trans
    (Finset.single_le_sum (f := fun y => ∑ j, r y j)
      (fun y _ => Finset.sum_nonneg fun j _ => hr _ _) (Finset.mem_univ x))

theorem density_labels [Nonempty κ] {H : Alg d} (hh : H.IsHermitian)
    {β : ℝ} (hb : 0 < β) (c : Convention) (F : Tests d) (x : S) (a : Labels d x)
    (ρ : Op (Config d × κ)) (y : ℝ) :
    let g := fun l => ∫ r, density β H (jump c β l H (letter F x a)) ρ y r
    Integrable g (obsMeasure c) ∧ (∫ l, g l ∂obsMeasure c) ≤
      exp (-(π+1)*|y|) * jointForm c β H F (kmsTest (thermalJoint κ β H) ρ (midZ y)) := by
  let _ := config_ne d
  let V := kmsTest (thermalJoint κ β H) ρ (midZ y)
  let C := exp (-(π+1)*|y|) * (Fintype.card κ : ℝ)⁻¹
  have hi (i j : κ) : Integrable (fun z =>
      observed β H (jump c β z H (letter F x a)) (block V i j)) (obsMeasure c) :=
    (obs_single hh (site_hermitian _ _ (F.herm x a)) hb c _).1
  dsimp only
  simp_rw [(density_integral hh hb _ ρ y).2]
  have h := int_double_sum hi C
  refine ⟨h.1,h.2.le.trans ?_⟩
  rw [jointForm,← mul_assoc]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum
    fun j _ => one_observation hb hh F (block V i j) x a) ?_
  unfold C
  positivity

theorem density_pay [Nonempty κ] {H : Alg d} (hh : H.IsHermitian)
    {β : ℝ} (hb : 0 < β) (c : Convention) (F : Tests d) (x : S) (a : Labels d x)
    (ρ : Op (Config d × κ)) {B Q : ℝ} (hB : 0 ≤ B) (hQ : 0 ≤ Q)
    (hl : ∀ l ∈ window, let J := jump c β l H (letter F x a)
      Integrable (fun r => ∫ y, density β H J ρ y r) →
      B ≤ Q * (∫ r, ∫ y, density β H J ρ y r)) :
    B ≤ Q * lineCost c β H F ρ := by
  let _ := config_ne d
  exact pay_integral c (fun y p => density β H (jump c β p.1 H (letter F x a)) ρ y p.2)
    (density_cont hh hb c (letter F x a) ρ) (fun y p => density_nn hb H (jump c β p.1 H (letter F x a)) ρ y p.2)
    (fun y l => (density_integral hh hb (jump c β l H (letter F x a)) ρ y).1)
    (fun y => (density_labels hh hb c F x a ρ y).1) (lineCost_int hh hb c F ρ)
    (fun y => (density_labels hh hb c F x a ρ y).2) hB hQ hl

end TwoD.D
