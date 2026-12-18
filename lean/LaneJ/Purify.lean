import Foundation

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

theorem extend_match {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (f g : E →ₗ[ℂ] V) (he : ∀ x, ‖f x‖ = ‖g x‖) :
    ∃ U : V →ₗᵢ[ℂ] V, U.toLinearMap.comp f = g := by
  have hf : Function.Surjective f.rangeRestrict :=
    LinearMap.range_eq_top.mp f.range_rangeRestrict
  have hk : LinearMap.ker f.rangeRestrict ≤ LinearMap.ker g := by
    intro x hx
    have hx' : f x = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    exact LinearMap.mem_ker.mpr (norm_eq_zero.mp ((he x).symm.trans (by rw [hx',norm_zero])))
  let L := f.rangeRestrict.liftOfSurjective hf ⟨g,hk⟩
  have hl (x) : L (f.rangeRestrict x) = g x := LinearMap.equivOfSurjective_apply _ _
  let M : LinearMap.range f →ₗᵢ[ℂ] V :=
    { toLinearMap := L
      norm_map' := by
        intro y
        obtain ⟨x,rfl⟩ := hf y
        rw [hl]
        exact (he x).symm }
  refine ⟨M.extend, LinearMap.ext fun x => ?_⟩
  exact (M.extend_apply (f.rangeRestrict x)).trans (hl x)

theorem purify (A B : Matrix ι κ ℂ) (he : A * Aᴴ = B * Bᴴ) :
    ∃ U : Matrix.unitaryGroup κ ℂ, A * (U : Op κ) = B := by
  have hh : ∀ x, ‖toEuclideanLin Aᴴ x‖ = ‖toEuclideanLin Bᴴ x‖ := by
    intro x
    have ha (M : Matrix ι κ ℂ) :
        ‖toEuclideanLin Mᴴ x‖ ^ 2 = (inner ℂ x (toEuclideanLin (M*Mᴴ) x)).re := by
      rw [show toEuclideanLin (M*Mᴴ) = (toEuclideanLin M).comp (toEuclideanLin Mᴴ)
          from toLpLin_mul_same _ _ _, LinearMap.comp_apply,
          toEuclideanLin_conjTranspose_eq_adjoint, ← LinearMap.adjoint_inner_left]
      simp [← Complex.ofReal_pow]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [ha,ha,he])
  obtain ⟨U,hu⟩ := extend_match _ _ hh
  let V : Op κ := toEuclideanLin.symm U.toLinearMap
  have hv : toEuclideanLin V = U.toLinearMap := LinearEquiv.apply_symm_apply _ _
  have hV : Vᴴ ∈ Matrix.unitaryGroup κ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose]
    apply toEuclideanLin.injective
    rw [show toEuclideanLin (Vᴴ*V) = (toEuclideanLin Vᴴ).comp (toEuclideanLin V)
         from toLpLin_mul_same _ _ _, toEuclideanLin_conjTranspose_eq_adjoint, hv,
         U.adjoint_comp_self']
    exact (toLpLin_one _).symm
  refine ⟨⟨Vᴴ,hV⟩, ?_⟩
  change A * Vᴴ = B
  apply Matrix.conjTranspose_injective
  rw [conjTranspose_mul,conjTranspose_conjTranspose]
  apply toEuclideanLin.injective
  rw [show toEuclideanLin (V*Aᴴ) = (toEuclideanLin V).comp (toEuclideanLin Aᴴ)
        from toLpLin_mul_same _ _ _, hv]
  exact hu

end TwoD.J
