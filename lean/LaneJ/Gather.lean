import LaneJ.Expanded
import LaneJ.Node

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {s t u v : Finset S} {A B X Y : Alg d}

open Real
set_option maxHeartbeats 1000000
variable {q b M N : ℝ} {k j : ℕ} {D E : ℕ → Finset S}


def shell (X : Alg d) (m : ℕ) (i : ℕ) := if i = m then X else 0

def Grouped (D : ℕ → Finset S) (k : ℕ) (X : Alg d) (M : ℝ) :=
  ∃ (m : ℕ) (Y : ℕ → Alg d), (∀ i, Supported d (D (k+i)) (Y i)) ∧
    (∀ i, ‖Y i‖ ≤ exp (-4*(i:ℝ))*M) ∧
    ∀ n, m ≤ n → ∑ i ∈ Finset.range (n+1), Y i = X

theorem gather_terms (hD : Monotone D) (h : Expanded d D 4 X M) (k : ℕ) :
    Grouped D k X M := by
  induction h with
  | @single X j hs =>
    refine ⟨j-k,shell X (j-k),?_,?_,?_⟩
    · intro i
      unfold shell
      split
      · exact supported_mono (hD (by omega)) hs
      · exact sup_zero .. 
    · intro i
      unfold shell
      split
      · rw [← mul_assoc,← exp_add]
        have hj : (i:ℝ) ≤ j := by exact_mod_cast (show i ≤ j by omega)
        exact le_mul_of_one_le_left (norm_nonneg _) (one_le_exp_iff.mpr (by linarith))
      · rw [norm_zero]; positivity
    · intro n hn
      simp [shell,Finset.mem_range,show j-k < n+1 by omega]
  | @add X Y M N _ _ ih ij =>
    obtain ⟨m,A,ha,he,hx⟩ := ih
    obtain ⟨n,B,hb,hf,hy⟩ := ij
    refine ⟨max m n,A+B,fun i => sup_add (ha i) (hb i),?_,?_⟩
    · intro i
      rw [Pi.add_apply,mul_add]
      exact (norm_add_le ..).trans (add_le_add (he i) (hf i))
    · intro p hp
      simp only [Pi.add_apply,Finset.sum_add_distrib,hx p (by omega),hy p (by omega)]
  | relax _ h ih =>
    obtain ⟨m,A,ha,he,hx⟩ := ih
    exact ⟨m,A,ha,fun i => (he i).trans (mul_le_mul_of_nonneg_left h (exp_pos _).le),hx⟩

def hermPart (X : Op ι) := (1/2:ℝ) • (X + Xᴴ)

theorem part_hermitian (X : Op ι) : (hermPart X).IsHermitian := by
  rw [IsHermitian,hermPart,conjTranspose_smul,star_trivial,conjTranspose_add,
    conjTranspose_conjTranspose,add_comm]

theorem part_norm (X : Op ι) : ‖hermPart X‖ ≤ ‖X‖ := by
  rw [hermPart,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have hn := norm_add_le X Xᴴ
  rw [Matrix.l2_opNorm_conjTranspose] at hn
  linarith

theorem gather (hD : Monotone D) (h : Expanded d D 4 X M) (hx : X.IsHermitian)
    (hk : M ≤ exp (b*k-4*(k:ℝ))) :
    ExpansionAt (fun i => D (k+i)) X b k := by
  obtain ⟨m,Y,hs,he,ht⟩ := gather_terms hD h k
  refine ⟨m,fun i => hermPart (Y i),fun i => sup_smul _ (sup_add (hs i) (sup_star (hs i))),
    fun i => part_hermitian _,?_,?_⟩
  · intro i
    apply ((part_norm (Y i)).trans (he i)).trans
    apply (mul_le_mul_of_nonneg_left hk (exp_pos _).le).trans_eq
    rw [← exp_add]; congr 1; ring
  · simp only [hermPart,← Finset.smul_sum,Finset.sum_add_distrib,← conjTranspose_sum,ht m le_rfl,hx.eq]
    module

end TwoD.J
