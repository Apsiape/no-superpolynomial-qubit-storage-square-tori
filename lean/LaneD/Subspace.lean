import LaneD.IntervalPatches
import LaneD.Projection
import LaneB.RowProject
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

abbrev HSVec (ι : Type) := EuclideanSpace ℂ (ι × ι)

def unvec (x : HSVec ι) : Op ι := Matrix.of fun i j => x (i,j)

theorem unvec_vec (X : Op ι) : unvec (vecHS X) = X := rfl

theorem vec_unvec (x : HSVec ι) : vecHS (unvec x) = x := rfl

theorem vec_inj : Function.Injective (vecHS (ι := ι)) := fun _ _ h => congrArg unvec h

theorem vec_inner (X Y : Op ι) : inner ℂ (vecHS X) (vecHS Y) = trace (Xᴴ * Y) := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,RCLike.inner_apply,mul_comm]
  rfl

theorem stable_projection {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (V : Submodule ℂ E) (T A : E → E)
    (ht : ∀ x y, T (x-y) = T x - T y) (ha : ∀ x y, inner ℂ (T x) y = inner ℂ x (A y))
    (h1 : ∀ x ∈ V, T x ∈ V) (h2 : ∀ x ∈ V, A x ∈ V) (x : E) :
    V.starProjection (T x) = T (V.starProjection x) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (h1 _ (Submodule.starProjection_apply_mem _ _))
  intro y hy
  rw [← ht,ha]
  exact Submodule.starProjection_inner_eq_zero _ _ (h2 _ hy)

def TwoSided (A B : Op ι) (x : HSVec ι) : HSVec ι := vecHS (A * unvec x * B)

theorem projection_twoSided (V : Submodule ℂ (HSVec ι)) (A B : Op ι)
    (h1 : ∀ x ∈ V, TwoSided A B x ∈ V) (h2 : ∀ x ∈ V, TwoSided Aᴴ Bᴴ x ∈ V)
    (x : HSVec ι) : V.starProjection (TwoSided A B x) = TwoSided A B (V.starProjection x) := by
  apply stable_projection V _ _ _ _ h1 h2
  · intro x y
    rw [TwoSided,show unvec (x-y) = unvec x - unvec y from rfl,mul_sub,sub_mul,map_sub]
    rfl
  · intro x y
    change inner ℂ (vecHS _) (vecHS (unvec y)) = inner ℂ (vecHS (unvec x)) (vecHS _)
    rw [vec_inner,vec_inner,conjTranspose_mul,conjTranspose_mul,mul_assoc Bᴴ,trace_mul_comm Bᴴ]
    simp only [mul_assoc]

structure Panel (d : Sites S) where
  patch : Finset S
  region : Finset S
  inside : patch ⊆ region
  L : Alg d
  R : Alg d
  left : IsUnit L
  right : IsUnit R
  ls : Supported d region L
  rs : Supported d region R

def lhsOp (p : Panel d) (A : Alg d) := p.L * A * p.L⁻¹
def rhsOp (p : Panel d) (A : Alg d) := p.R⁻¹ * A * p.R

def Intertwines (p : Panel d) (X : Op (Config d × κ)) :=
  ∀ A, Supported d p.patch A → liftR κ (lhsOp p A) * X = X * liftR κ (rhsOp p A)

def panelSpace (κ : Type) [Fintype κ] [DecidableEq κ] (p : Panel d) :
    Submodule ℂ (HSVec (Config d × κ)) where
  carrier := {x | Intertwines p (unvec x)}
  zero_mem' := by
    intro A _
    rw [show unvec (0:HSVec (Config d × κ)) = 0 from rfl,mul_zero,zero_mul]
  add_mem' := by
    intro x y hx hy A ha
    rw [show unvec (x+y) = unvec x + unvec y from rfl,mul_add,add_mul,hx A ha,hy A ha]
  smul_mem' := by
    intro c x hx A ha
    rw [show unvec (c • x) = c • unvec x from rfl,mul_smul_comm,smul_mul_assoc,hx A ha]

end TwoD.D
