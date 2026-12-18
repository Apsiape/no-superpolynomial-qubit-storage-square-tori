import LaneB.Modular
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


theorem ce_inv (A : Op ι) (z : ℂ) : (ce A z)⁻¹ = ce A (-z) :=
  Matrix.inv_eq_left_inv (ce_pair_left _ _)

theorem echoZ_inv (A B : Op ι) (z : ℂ) : (echoZ A B z)⁻¹ = echoZ B A z := by
  rw [echoZ,Matrix.mul_inv_rev,ce_inv,ce_inv,neg_neg,echoZ]

theorem rightOrbit_inv (A B H : Op ι) (z : ℂ) :
    rightOrbit A B H z = (leftOrbit A B H z)⁻¹ := by
  rw [leftOrbit,Matrix.mul_inv_rev,ce_inv,echoZ_inv,rightOrbit]

theorem bottom_i (t : ℝ) : bottom t * Complex.I = 1/2+(t:ℂ)*Complex.I := by
  unfold bottom
  linear_combination -(1/2:ℂ)*Complex.I_sq

theorem echoZ_bottom (A B : Op ι) (t : ℝ) : echoZ A B (bottom t) =
    boltz (1/2) A * echo A B t * (boltz (1/2) B)⁻¹ := by
  rw [echoZ,bottom_i,← echoZ_real,echoZ,← ce_half,← ce_half,ce_inv,neg_neg,
    neg_add,ce_add,add_comm (1/2:ℂ),ce_add B]
  simp only [mul_assoc]

theorem left_bottom {B Y : Op ι} (hb : B.IsHermitian) (hy : IsUnit Y)
    (A : Op ι) (t : ℝ) :
    let X := dressed B Y
    leftOrbit A B (zLog X) (bottom t) =
      boltz (1/2) A * echo A B t * Y * (zPolar X)ᴴ * wave (zLog X) t := by
  intro X
  have h : ce (zLog X) (1/2) = boltz (1/2) B * Y * (zPolar X)ᴴ :=
    (zPolar_right (dressed_unit hb hy)).symm
  rw [leftOrbit,echoZ_bottom,bottom_i,ce_add,h,wave_eq]
  simp only [mul_assoc]
  rw [← mul_assoc (boltz (1/2) B)⁻¹,inv_l (boltz_pd hb _).isUnit,one_mul]

theorem bottom_factor {G Q V U Y L : Op ι} (hg : IsUnit G)
    (hl : IsUnit L) (hq : Q ∈ unitary (Op ι)) (hv : V ∈ unitary (Op ι))
    (hu : U ∈ unitary (Op ι)) (E : Op ι) :
    let D := G*(Y*L)
    let Z := G*Q*Y*Vᴴ*U
    similarity D (Z * E * Z⁻¹) = similarity (Y*L) Q *
      similarity L (Vᴴ * (U*E*Uᴴ) * V) * similarity (Y*L) Qᴴ := by
  intro D Z
  have hl' : (Y*L)*L⁻¹ = Y := by rw [mul_assoc,inv_r hl,mul_one]
  have he : L*(Y*L)⁻¹ = Y⁻¹ := by rw [Matrix.mul_inv_rev,← mul_assoc,inv_r hl,one_mul]
  have h1 : D⁻¹ * Z = similarity (Y*L) Q * L⁻¹ * Vᴴ * U := by
    unfold D Z
    rw [Matrix.mul_inv_rev,similarity_apply,mul_assoc _ (Y*L) L⁻¹,hl']
    simp only [← mul_assoc]
    rw [mul_assoc _ G⁻¹ G,inv_l hg,mul_one]
  have h2 : Z⁻¹ * D = Uᴴ * V * L * similarity (Y*L) Qᴴ := by
    unfold D Z
    simp only [Matrix.mul_inv_rev,unitary_inv hu,unitary_inv hq]
    have hV : (Vᴴ)⁻¹ = V := by rw [unitary_inv (show Vᴴ ∈ unitary _ from unitary_star hv),
      conjTranspose_conjTranspose]
    rw [hV,similarity_apply]
    simp only [mul_assoc]
    rw [← mul_assoc G⁻¹,inv_l hg,one_mul,← mul_assoc L,he]
  rw [similarity_apply,← mul_assoc D⁻¹ (Z * E) Z⁻¹,← mul_assoc D⁻¹ Z E,h1,mul_assoc _ Z⁻¹ D,h2,similarity_apply L]
  simp only [mul_assoc]

theorem bottom_mod {A B Y L : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hy : IsUnit Y) (hl : IsUnit L) (E : Op ι) (t : ℝ) :
    let X := dressed B Y
    let M := zLog X
    let V := zPolar X
    let D := boltz (1/2) A * (Y*L)
    similarity D (modPath A B M E (bottom t)) =
      similarity (Y*L) (echo A B t) *
      similarity L (Vᴴ * evolve M E t * V) * similarity (Y*L) (echo B A t) := by
  intro X M V D
  rw [modPath,rightOrbit_inv,show M = zLog (dressed B Y) from rfl,left_bottom hb hy,
    ← echo_adj ha hb,evolve,← adj_wave (zLog_herm _)]
  exact bottom_factor (boltz_pd ha _).isUnit hl (echo_unitary ha hb t)
    (zPolar_unitary (dressed_unit hb hy)) (wave_unitary (zLog_herm _) _) E


end TwoD.B
