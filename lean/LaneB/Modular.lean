import LaneB.Jump
import LaneB.BandRecovery
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


def leftOrbit (A B H : Op ι) (z : ℂ) := echoZ A B z * ce H (z*Complex.I)

def rightOrbit (A B H : Op ι) (z : ℂ) := ce H (-(z*Complex.I)) * echoZ B A z

def modPath (A B H E : Op ι) (z : ℂ) := leftOrbit A B H z * E * rightOrbit A B H z

theorem mod_diff (A B H E : Op ι) : Differentiable ℂ (modPath A B H E) := by
  have h : Differentiable ℂ (fun z => z * Complex.I) := by fun_prop
  exact (((echoZ_diff A B).mul ((ce_diff H).comp h)).mul (differentiable_const E)).mul
    (((ce_diff H).comp h.neg).mul (echoZ_diff B A))

theorem mod_mild {A B H : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian) (hh : H.IsHermitian)
    (E : Op ι) : mild (modPath A B H E) := by
  have hu : stripHalf (fun z => ce H (-(z*Complex.I))) := by
    obtain ⟨C,hc,h⟩ := ce_bound hh
    exact ⟨C,hc,fun z hz => h _ (by simpa using hz.trans (show (1:ℝ)/2 ≤ 1 by norm_num))⟩
  obtain ⟨C,_,hc⟩ := stripHalf_mul (stripHalf_mul
    (stripHalf_mul (echoZ_bound ha hb) (ce_i_bound hh)) (stripHalf_const E))
      (stripHalf_mul hu (echoZ_bound hb ha))
  refine ⟨C,0,fun z hz => ?_⟩
  rw [zero_mul,Real.exp_zero,mul_one]
  exact hc _ (abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩)

theorem mod_real (A B H E : Op ι) (t : ℝ) :
    modPath A B H E t = evolve A (evolve B (evolve H E t) t) (-t) := by
  simp only [modPath,leftOrbit,rightOrbit,echoZ_real,echo,evolve,neg_neg,wave_eq,
    Complex.ofReal_neg,neg_mul,mul_assoc]

theorem mod_zero (A B H E : Op ι) : modPath A B H E 0 = E := by
  simpa only [Complex.ofReal_zero,neg_zero,evolve_zero] using mod_real A B H E 0

theorem mod_evolve_herm {A E : Op ι} (ha : A.IsHermitian) (he : E.IsHermitian) (t : ℝ) :
    (evolve A E t).IsHermitian := by
  rw [Matrix.IsHermitian,evolve,conjTranspose_mul,conjTranspose_mul,adj_wave ha,
    adj_wave ha,he.eq,neg_neg,mul_assoc]

theorem mod_herm {A B H E : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hh : H.IsHermitian) (he : E.IsHermitian) (t : ℝ) : (modPath A B H E t).IsHermitian := by
  rw [mod_real]
  exact mod_evolve_herm ha (mod_evolve_herm hb (mod_evolve_herm hh he _) _) _

def modSplit {A B H : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian) (hh : H.IsHermitian) :
    Op ι →L[ℂ] Op ι :=
  LinearMap.toContinuousLinearMap {
    toFun := fun E => splitOp (modPath A B H E)
    map_add' := by
      intro X Y
      have he (t : ℝ) : kernelPole (modPath A B H (X+Y)) t =
          kernelPole (modPath A B H X) t + kernelPole (modPath A B H Y) t := by
        simp only [kernelPole,modPath,mul_add,add_mul,smul_add]
      unfold splitOp
      simp_rw [he]
      rw [integral_add (pole_int (mod_diff _ _ _ _) (mod_mild ha hb hh X))
        (pole_int (mod_diff _ _ _ _) (mod_mild ha hb hh Y)),smul_add]
    map_smul' := by
      intro c X
      simp only [splitOp,kernelPole,modPath,Matrix.mul_smul,Matrix.smul_mul,
        smul_comm _ c,integral_smul, RingHom.id_apply] }

theorem mod_split_eq {A B H : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hh : H.IsHermitian) (E : Op ι) :
    modSplit ha hb hh E = splitOp (modPath A B H E) := rfl

theorem mod_split_sum {A B H E : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hh : H.IsHermitian) (he : E.IsHermitian) :
    modSplit ha hb hh E + (modSplit ha hb hh E)ᴴ = E :=
  (split _ (mod_diff A B H E) (mod_herm ha hb hh he) (mod_mild ha hb hh E)).trans (mod_zero _ _ _ _)


end TwoD.B
