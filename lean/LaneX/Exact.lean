import LaneX.Join
import LaneX.Restore

noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.X
open TwoD.B TwoD.J

set_option linter.unusedSectionVars false

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {F : Interaction e}
variable {d₀ z m : ℕ} {r J β C c A B H Q q : ℝ} {t : PerRates}

variable (g : Mesh L n h) (D : Interaction e) (b : Base g e)

def angularV (i : Torus n) := insideH D (vertex g i) - b.K i
def angularU (i : Torus n) := spin (b.K i) (angularV g D b i)
def angularF (i : Torus n) := restore (b.K i) (angularV g D b i)
def weight (i : Torus n) := boltz (1/2) (b.K i) * angularF g D b i
def entire (i : Torus n) := angularF g D b i * perPatch g D i
def amplitude (i : Torus n) := weight g D b i * perPatch g D i

theorem angular_herm (i : Torus n) : (angularV g D b i).IsHermitian :=
  (part_herm D _).sub (b.herm i)

theorem angular_local (i : Torus n) :
    Supported e (vertex g i) (angularU g D b i) ∧ Supported e (vertex g i) (angularF g D b i) :=
  local_restore (b.herm i) (angular_herm g D b i) (b.supp i)
    (supported_sub (inside_local _ _) (b.supp i))

theorem weight_local (i : Torus n) : Supported e (vertex g i) (weight g D b i) :=
  support_pair (half_local (b.supp i)) (angular_local g D b i).2

theorem entire_unit (i : Torus n) : IsUnit (entire g D b i) :=
  (restore_unit (b.herm i) (angular_herm g D b i)).mul (left_unit (per_cont g D i) 1)

theorem angular_eq (i : Torus n) :
    boltz (1/2) (insideH D (vertex g i)) = angularU g D b i * weight g D b i := by
  have hp := restore_half (b.herm i) (angular_herm g D b i)
  rw [show b.K i + angularV g D b i = insideH D (vertex g i) by unfold angularV; abel,
    mul_assoc] at hp
  exact hp

def basis : Matrix.unitaryGroup (Config e) ℂ :=
  ⟨perU g D * word (angularU g D b),
    Submonoid.mul_mem _ (spin_unitary (ground_herm g D) (removed_herm g D))
      (word_unitary (fun i => spin_unitary (b.herm i) (angular_herm g D b i)))⟩

theorem angular_product (hh : 0 < h) (ha : apart D (vertex g)) :
    boltz (1/2) (ground g D) = word (angularU g D b) *
      boltz (1/2) (outsideH D (vertex g)) * word (weight g D b) := by
  have ho := outside_local D (vertex g)
  have hi := sum_local (fun i => inside_local D (vertex g i))
  have hu := word_local (fun i => (angular_local g D b i).1)
  have hc := (supported_prod _ _ _ _ ho hi).2 disjoint_compl_left
  have hcu := (supported_prod _ _ _ _ (half_local ho) hu).2 disjoint_compl_left
  rw [ground,stage_zero ha,half_sum hc,word_half (fun i => inside_local D (vertex g i))
    (vertex_sep hh g),← hcu.eq,mul_assoc]
  congr 1
  rw [word_zip (fun i j hij => (supported_prod _ _ _ _ (angular_local g D b i).1
    (weight_local g D b j)).2 (vertex_sep hh g i j hij))]
  exact congrArg word (funext (angular_eq g D b))

theorem full_product (hh : 0 < h) (ha : apart D (vertex g)) :
    boltz (1/2) (energy D) = (basis g D b : Alg e) *
      (boltz (1/2) (outsideH D (vertex g))*word (weight g D b)*leftFlow (uncut g D) 1) := by
  rw [energy_split ha]
  change boltz _ (ground g D + removed g D) = _
  rw [restore_half (ground_herm g D) (removed_herm g D),angular_product g D b hh ha]
  change perU g D * _ * leftFlow (uncut g D) 1 =
    (perU g D * word (angularU g D b)) * _
  simp only [mul_assoc]

theorem amplitude_local (i : Torus n) :
    Supported e (blockAt g i) (amplitude g D b i) :=
  support_pair (supported_mono Finset.subset_union_left (weight_local g D b i)) (per_local g D i 1)

theorem truncated_product (hh : 0 < h) :
    word (weight g D b) * leftFlow (summed g D) 1 = word (amplitude g D b) := by
  rw [per_word g D hh]
  exact word_zip fun i j hij => (supported_prod _ _ _ _ (weight_local g D b i)
    (per_local g D j 1)).2 ((block_sep hh g i j hij).mono_left Finset.subset_union_left)

def raw (F : Interaction e) (β : ℝ) : Raw e n :=
  let D := scaled F β
  ⟨basis g D b,(Real.sqrt (partition β (energy F)))⁻¹ • boltz (1/2) (outsideH D (vertex g)),
    word (weight g D b),amplitude g D b,margin g,summed g D,uncut g D⟩

theorem exact_frame (hs : Sheet d₀ r J z F) (hβ : 0 < β) (hh : 0 < h)
    (hr : ⌈r⌉₊ ≤ h) : Exact g F β (raw g b F β) := by
  let D := scaled F β
  have ha : apart D (vertex g) := vertices_apart (scale_sheet hs hβ) hh hr g
  refine ⟨summed_cont g D,filter_cont (ground_herm g D) (removed_herm g D),
    block_sep hh g,margin_out hh g,amplitude_local g D b,
    supported_scale (half_local (outside_local D (vertex g))) _,truncated_product g D b hh,?_⟩
  apply gram_rotation
  simp only [raw,G,scaled_half,full_product g D b hh ha,smul_mul_assoc,mul_smul_comm,D]

theorem patch_factor (F : Interaction e) (β : ℝ) (i : Torus n) :
    (frame (raw g b F β)).patch i =
      boltz (1/2) (b.K i) * (entire g (scaled F β) b i * (entire g (scaled F β) b i)ᴴ) *
        (boltz (1/2) (b.K i))ᴴ := by
  change zGram (amplitude g (scaled F β) b i) = _
  simp only [zGram,amplitude,weight,entire,conjTranspose_mul,mul_assoc]

end TwoD.X
