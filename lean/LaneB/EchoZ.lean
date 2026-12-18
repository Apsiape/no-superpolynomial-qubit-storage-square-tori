import LaneB.Shift
import LaneB.ColumnCompare
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

theorem stripHalf_const (A : Op ι) : stripHalf (fun _ => A) := ⟨_,norm_nonneg _,fun _ _ => le_rfl⟩

theorem stripHalf_mul {f g : ℂ → Op ι} (hf : stripHalf f) (hg : stripHalf g) :
    stripHalf (fun z => f z * g z) := by
  obtain ⟨A,ha,hA⟩ := hf
  obtain ⟨B,hb,hB⟩ := hg
  exact ⟨A*B,mul_nonneg ha hb,fun z hz =>
    (norm_mul_le _ _).trans (mul_le_mul (hA z hz) (hB z hz) (norm_nonneg _) ha)⟩

theorem stripHalf_lift {f : ℂ → Op ι} (hf : stripHalf f) :
    stripHalf (fun z => liftR κ (f z)) := by
  obtain ⟨C,hc,h⟩ := hf
  exact ⟨_,hc,fun z hz => (lift_norm _).trans (h z hz)⟩

def echoZ (A B : Op ι) (z : ℂ) := ce A (-(z*Complex.I)) * ce B (z*Complex.I)

theorem echoZ_diff (A B : Op ι) : Differentiable ℂ (echoZ A B) := by
  have h : Differentiable ℂ (fun z => z * Complex.I) := by fun_prop
  have he := ((ce_diff A).comp h.neg).mul ((ce_diff B).comp h)
  exact he

theorem echoZ_bound {A B : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    stripHalf (echoZ A B) := by
  obtain ⟨C,hc,h⟩ := ce_bound ha
  apply stripHalf_mul (f := fun z => ce A (-(z*Complex.I))) _ (ce_i_bound hb)
  exact ⟨C,hc,fun z hz => h _ (by simpa using hz.trans (show (1:ℝ)/2 ≤ 1 by norm_num))⟩

theorem echoZ_real (A B : Op ι) (t : ℝ) : echoZ A B t = echo A B t := by
  rw [echo,echoZ,wave_eq,wave_eq,Complex.ofReal_neg,neg_mul]

theorem echo_adj {A B : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian) (t : ℝ) :
    (echo A B t)ᴴ = echo B A t := by
  rw [echo,echo,conjTranspose_mul,adj_wave ha,adj_wave hb,neg_neg]

theorem ce_half (A : Op ι) : ce A (-(1/2)) = boltz (1/2) A := by
  rw [show -(1/2:ℂ) = ↑(-(1/2):ℝ) by norm_num,ce_real,neg_neg]

theorem echoZ_edge (A B : Op ι) (t : ℝ) :
    boltz (1/2) A * echoZ A B (t+↑((1:ℝ)/2)*Complex.I) =
    echo A B t * boltz (1/2) B := by
  rw [← echoZ_real,echoZ,echoZ,← ce_half,← ce_half,
    show ((t:ℂ)+↑((1:ℝ)/2)*Complex.I)*Complex.I = t*Complex.I + -(1/2) by
      push_cast
      linear_combination (1/2:ℂ)*Complex.I_sq,
    ← mul_assoc,← ce_add,show -(1/2:ℂ) + -(t*Complex.I + -(1/2)) = -(t*Complex.I) by ring,
    ce_add B,mul_assoc]

theorem echoZ_edge_inv {A B : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian) (t : ℝ) :
    echoZ B A (t+↑((1:ℝ)/2)*Complex.I) * (boltz (1/2) A)⁻¹ =
      (boltz (1/2) B)⁻¹ * echo B A t := by
  have he := congrArg (fun X => (boltz (1/2) B)⁻¹ * X * (boltz (1/2) A)⁻¹) (echoZ_edge B A t)
  change (boltz (1/2) B)⁻¹ * _ * _ = (boltz (1/2) B)⁻¹ * _ * _ at he
  rw [← mul_assoc,inv_l (boltz_pd hb _).isUnit,one_mul,mul_assoc _ (echo _ _ _ * _),
    mul_assoc (echo _ _ _),inv_r (boltz_pd ha _).isUnit,mul_one] at he
  exact he

end TwoD.B
