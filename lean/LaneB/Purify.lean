import LaneB.ChannelBand
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {τ : Type} [Fintype τ] [DecidableEq τ]

theorem eLin_mul (A : Matrix ι κ ℂ) (B : Matrix κ τ ℂ) :
    toEuclideanLin (A*B) = A.toEuclideanLin.comp B.toEuclideanLin := by
  simp only [toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.toLin_mul _ (EuclideanSpace.basisFun κ ℂ).toBasis _ A B

theorem eLin_one : toEuclideanLin (1:Op ι) = LinearMap.id := by
  rw [toEuclideanLin_eq_toLin_orthonormal,Matrix.toLin_one]

theorem extendGram {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [FiniteDimensional ℂ E]
    [FiniteDimensional ℂ F] (A B : E →ₗ[ℂ] F)
    (h : A.adjoint.comp A = B.adjoint.comp B) :
    ∃ V : F →ₗᵢ[ℂ] F, V.toLinearMap.comp A = B := by
  obtain ⟨g,hg⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have he (x : LinearMap.range A) : A (g x) = x := congrArg Subtype.val
    (DFunLike.congr_fun hg x)
  have hi (x y : E) : inner ℂ (A x) (A y) = inner ℂ (B x) (B y) := by
    have hh := DFunLike.congr_fun h x
    rw [LinearMap.comp_apply,LinearMap.comp_apply] at hh
    rw [← LinearMap.adjoint_inner_left A,hh,LinearMap.adjoint_inner_left]
  have hn (x : LinearMap.range A) : ‖B (g x)‖ = ‖x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sq_eq_re_inner (𝕜 := ℂ),
      ← hi,he]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) (x:F)).symm
  let U : LinearMap.range A →ₗᵢ[ℂ] F := ⟨B.comp g,hn⟩
  refine ⟨U.extend,?_⟩
  apply LinearMap.ext
  intro x
  change U.extend (↑(A.rangeRestrict x) : F) = B x
  rw [LinearIsometry.extend_apply]
  change B (g (A.rangeRestrict x)) = B x
  rw [← sub_eq_zero,← map_sub]
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [← hi,map_sub,he]
  simp

theorem isometry_gram {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (V : F →ₗᵢ[ℂ] F) :
    V.toLinearMap.adjoint.comp V.toLinearMap = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [LinearMap.comp_apply,LinearMap.adjoint_inner_left]
  exact V.inner_map_map x y

theorem purify (A B : Matrix ι κ ℂ) (h : A*Aᴴ = B*Bᴴ) :
    ∃ U : Matrix.unitaryGroup κ ℂ, A * (U : Op κ) = B := by
  have he := congrArg toEuclideanLin h
  rw [eLin_mul,eLin_mul] at he
  obtain ⟨V,hV⟩ := extendGram (Aᴴ).toEuclideanLin (Bᴴ).toEuclideanLin (by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint,← toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_conjTranspose,conjTranspose_conjTranspose]; exact he)
  let U := toEuclideanLin.symm V.toLinearMap
  have hu : U.toEuclideanLin = V.toLinearMap := LinearEquiv.apply_symm_apply _ _
  have h1 : Uᴴ * U = 1 := by
    apply toEuclideanLin.injective
    rw [eLin_mul,toEuclideanLin_conjTranspose_eq_adjoint,hu,eLin_one,isometry_gram]
  have h2 : U*Aᴴ = Bᴴ := by
    apply toEuclideanLin.injective
    rw [eLin_mul,hu,hV]
  refine ⟨⟨Uᴴ,Matrix.mem_unitaryGroup_iff.mpr ?_⟩,?_⟩
  · rw [star_eq_conjTranspose,conjTranspose_conjTranspose,h1]
  · simpa using congrArg Matrix.conjTranspose h2


end TwoD.B
