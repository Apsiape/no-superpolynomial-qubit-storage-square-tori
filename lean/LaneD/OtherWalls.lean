import LaneD.LocalDifference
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
def rimTerm (g : Mesh L n h) (F : Interaction e) (i : Torus n) := X.wall F (vertex g i)
def rimBase (g : Mesh L n h) (F : Interaction e) (i : Torus n) := energy F - rimTerm g F i
theorem rim_herm (g : Mesh L n h) (F : Interaction e) (i : Torus n) :
    (rimTerm g F i).IsHermitian := part_herm _ _
theorem rim_base_herm (g : Mesh L n h) (F : Interaction e) (i : Torus n) :
    (rimBase g F i).IsHermitian := (energy_hermitian _).sub (rim_herm ..)

def localSize (r J : ℝ) (z h : ℕ) := exp h * (X.density r J z * exp h)
theorem size_nn (r J : ℝ) (z h : ℕ) : 0 ≤ localSize r J z h := by
  have := X.density_nn r J z
  unfold localSize
  positivity

theorem rim_size (hs : Sheet d₀ r J z F) (hh : 0 < h) (g : Mesh L n h) (i : Torus n) :
    ‖rimTerm g F i‖ ≤ X.density r J z * exp h := by
  have he := root_bound hs hh g i
  rw [root,norm_neg] at he
  exact he.trans (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (h:ℝ)])
    (X.density_nn ..))

theorem other_walls (hs : Sheet d₀ r J z F) (hh : 0 < h) (hr : ⌈r⌉₊ ≤ h/100)
    (hl : volume L ≤ exp h) (g : Mesh L n h) (i : Torus n) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    let Y := ground g F + t • removed g F - (rimBase g F i + t • rimTerm g F i)
    Supported e (shellAt g i)ᶜ Y ∧ ‖Y‖ ≤ localSize r J z h := by
  let a := Finset.univ.erase i
  have he : energy F = ground g F + removed g F := energy_split (vertices_apart hs hh (by omega) g)
  have hw : removed g F = rimTerm g F i + ∑ j ∈ a, rimTerm g F j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  dsimp only
  rw [rimBase,he,hw,smul_add,show ∀ X V B : Alg e, X + (t • V + t • B) -
    (X + (V+B) - V + t • V) = (t-1) • B by
      intro X V B; rw [sub_smul,one_smul]; abel]
  constructor
  · apply sup_smul
    apply supported_sum
    intro j hj
    apply supported_mono _ (wall_local hs (vertex g j))
    intro x hx
    exact Finset.mem_compl.mpr fun h' =>
      Finset.disjoint_left.mp (block_sep hh g j i (Finset.mem_erase.mp hj).1)
        (shell_inc g j (strip_inc hr g j (ball_intro hx _))) (shell_inc g i h')
  rw [norm_smul,Real.norm_eq_abs]
  apply (mul_le_of_le_one_left (norm_nonneg _) (show |t-1| ≤ 1 by
    rw [abs_le]; constructor <;> linarith [ht.1,ht.2])).trans
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (s := a) (fun j _ => rim_size hs hh g j)).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_le_univ a)).trans
    ((nodes_le g hh).trans hl)) (mul_nonneg (X.density_nn ..) (exp_pos _).le)

end TwoD.D
