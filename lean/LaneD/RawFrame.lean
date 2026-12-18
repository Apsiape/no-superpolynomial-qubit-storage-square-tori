import LaneD.GateState
import LaneB.RecoveryResults
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.B TwoD.X
open TwoD.J (Mesh vertex volume)
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {F : Interaction e}
variable {d₀ z : ℕ} {r J β C q y : ℝ}

open Real
theorem scaled_unit {X : Op ι} (hx : IsUnit X) {a : ℝ} (ha : 0 < a) : IsUnit (a • X) := by
  obtain ⟨u,rfl⟩ := hx
  refine ⟨⟨_,a⁻¹ • (↑u⁻¹ : Op ι),?_,?_⟩,rfl⟩
  · rw [smul_mul_assoc,mul_smul_comm,smul_smul,mul_inv_cancel₀ ha.ne',one_smul,Units.mul_inv]
  · rw [smul_mul_assoc,mul_smul_comm,smul_smul,inv_mul_cancel₀ ha.ne',one_smul,Units.inv_mul]

theorem raw_unit (g : Mesh L n h) (b : X.Base g e) (F : Interaction e) (β : ℝ) :
    IsUnit (raw g b F β).K := by
  let _ := config_ne e
  exact scaled_unit (boltz_pd (part_herm _ _) _).isUnit (inv_pos.mpr
    (Real.sqrt_pos.mpr (partition_pos (energy_hermitian _) _)))

theorem raw_frame {p : Raw e n} (he : X.Exact g F β p) (hk : IsUnit p.K) :
    TwoD.J.Exterior g (G β (energy F)) (X.frame p) 16 ∧ IsUnit (X.frame p).K := by
  have hw := gibbs_hs F β
  have h1 : TwoD.hs (p.K*p.V*leftFlow p.b 1) = 1 := by
    have hm := congrArg mass he.gram
    rw [zGram,zGram,mass_amp,mass_amp,← hs_sq,← hs_sq,rotate_hs,hw] at hm
    nlinarith [show 0 ≤ TwoD.hs (p.K*p.V*leftFlow p.b 1) from Real.sqrt_nonneg _]
  have hu := left_unit he.ha 1
  have hh := trunc_mass hu h1
  exact ⟨B.exterior he.sep he.outside he.patches he.edge he.factor hh hu he.gram hw le_rfl,
    scaled_unit hk (Real.sqrt_pos.mpr (inv_pos.mpr hh))⟩

end TwoD.D
