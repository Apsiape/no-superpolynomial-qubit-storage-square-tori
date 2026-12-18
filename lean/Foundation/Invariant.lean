import Foundation.Geometry
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


theorem trace_cs (A B : Op ι) : ‖trace (Aᴴ * B)‖ ≤ hs A * hs B := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (vecHS A) (vecHS B)
  rw [vecHS_norm, vecHS_norm, PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm] at h
  simpa only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
    RCLike.inner_apply, mul_comm] using! h

theorem channel_dual (E : Channel ι κ) (X : Op ι) (Y : Op κ) :
    trace (E.act X * Y) = trace (X * adjAct E Y) := by
  simp only [Channel.act, adjAct, Matrix.sum_mul, Matrix.mul_sum, trace_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (E.K j), Matrix.mul_assoc, Matrix.mul_assoc]

theorem channel_tp (E : Channel ι κ) (X : Op ι) : trace (E.act X) = trace X := by
  simpa [adjAct, E.tp] using channel_dual E X 1

theorem trace_repr (F : Tests d) (x : S) (u : Op (Local d x) →ₗ[ℂ] ℂ) :
    ∃ Z, ∀ A, u A = trace (A * Z) := by
  refine ⟨∑ i, u (F.F x i) • F.F x i, fun A => ?_⟩
  have he := congrArg u (tests_expand F x A)
  rw [← he, map_sum, Matrix.mul_sum, trace_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, mul_smul_comm, trace_smul, smul_eq_mul, smul_eq_mul, trace_mul_comm, mul_comm]

theorem test_invariance (F F' : Tests d) (x : S) (u : Op (Local d x) →ₗ[ℂ] Op ι) :
    ∑ a, hsSq (u (F.F x a)) = ∑ a, hsSq (u (F'.F x a)) := by
  simp only [hs_entries]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun a j => ∑ i, ‖u (F'.F x a) i j‖ ^ 2)]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm, Finset.sum_comm (f := fun a i => ‖u (F'.F x a) i j‖ ^ 2)]
  apply Finset.sum_congr rfl
  intro i _
  let v : Op (Local d x) →ₗ[ℂ] ℂ :=
    { toFun := fun A => u A i j
      map_add' := by intros; rw [map_add]; rfl
      map_smul' := by intros; rw [map_smul]; rfl }
  obtain ⟨Z,hZ⟩ := trace_repr F x v
  change (∑ a, ‖v (F.F x a)‖ ^ 2) = ∑ a, ‖v (F'.F x a)‖ ^ 2
  simp_rw [hZ, ← trace_parseval]

def siteMap (d : Sites S) (x : S) : Op (Local d x) →ₗ[ℂ] Alg d where
  toFun := site d x
  map_add' := by intros; ext i j; simp [site]; split <;> simp
  map_smul' := by intros; ext i j; simp [site]

def commMap (W X : Op ι) : Op ι →ₗ[ℂ] Op ι where
  toFun := fun A => bracket A X * W
  map_add' := by intros; simp only [bracket, add_mul, mul_add, sub_mul]; abel
  map_smul' := by intros; simp only [bracket, smul_mul_assoc, mul_smul_comm, ← smul_sub, RingHom.id_apply]

theorem grad_invariant (F F' : Tests d) (W X : Alg d) : grad F W X = grad F' W X :=
  Finset.sum_congr rfl fun x _ => test_invariance F F' x ((commMap W X).comp (siteMap d x))

def attachId : Op ι →ₗ[ℂ] Op (ι × Bit) where
  toFun := fun A => A ⊗ₖ (1 : Op Bit)
  map_add' := by intros; rw [add_kronecker]
  map_smul' := by intros; rw [smul_kronecker]; rfl

theorem jointGrad_invariant (F F' : Tests d) (W : Alg d) (X : Op (Config d × Bit)) :
    jointGrad F W X = jointGrad F' W X :=
  Finset.sum_congr rfl fun x _ =>
    test_invariance F F' x ((commMap (jointG W) X).comp (attachId.comp (siteMap d x)))

end TwoD
