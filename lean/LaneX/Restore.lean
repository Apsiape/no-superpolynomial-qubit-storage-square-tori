import LaneX.Product
import LaneX.Margin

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

theorem local_integral {s : Finset S} {K V : Alg d} (hk : K.IsHermitian)
    (hk' : Supported d s K) (hv : Supported d s V) {y : ℝ} (hy : |y| ≤ 1/2) :
    Supported d s (cutIntegral y K V) := by
  let P := ContinuousLinearMap.id ℂ (Alg d) - projectOnto d s
  have he (u : ℝ) : ‖P (evolve K V u)‖ ≤ 0 * Real.exp ((0:ℝ)*|u|) := by
    have hs : Supported d s (evolve K V u) :=
      support_pair (support_pair (supported_wave hk' _) hv) (supported_wave hk' _)
    change ‖evolve K V u - projectOnto d s (evolve K V u)‖ ≤ _
    rw [project_fixed hs,sub_self,norm_zero,zero_mul]
  have hc := cut_bound hk hy P le_rfl he
  rw [zero_mul] at hc
  have hz := norm_eq_zero.mp (le_antisymm hc (norm_nonneg _))
  have hg : cutIntegral y K V = projectOnto d s (cutIntegral y K V) := sub_eq_zero.mp hz
  rw [hg]
  exact project_support _ _

def spin (K V : Op ι) := leftFlow (genA K V) 1

def filterPath (K V : Op ι) (t : ℝ) := genB K V (1-t)

def restore (K V : Op ι) := leftFlow (filterPath K V) 1

theorem filter_cont {K V : Op ι} (hk : K.IsHermitian) (hv : V.IsHermitian) :
    Continuous (filterPath K V) :=
  (genB_cont hk hv).comp (continuous_const.sub continuous_id)

theorem spin_unitary {K V : Op ι} (hk : K.IsHermitian) (hv : V.IsHermitian) :
    spin K V ∈ Matrix.unitaryGroup ι ℂ := cut_unitary hk hv _

theorem restore_unit {K V : Op ι} (hk : K.IsHermitian) (hv : V.IsHermitian) :
    IsUnit (restore K V) := left_unit (filter_cont hk hv) _

theorem local_restore {s : Finset S} {K V : Alg d} (hk : K.IsHermitian) (hv : V.IsHermitian)
    (hl : Supported d s K) (hl' : Supported d s V) :
    Supported d s (spin K V) ∧ Supported d s (restore K V) := by
  have hs (t : ℝ) : Supported d s (K + t • V) :=
    support_iff_miss.mpr fun x hx a b =>
      (support_iff_miss.mp hl x hx a b).add_left
        ((support_iff_miss.mp hl' x hx a b).smul_left _)
  constructor
  · refine left_supported (genA_cont hk hv) (fun t => ?_) _
    rw [genA,generator_A (segment_herm hk hv _)]
    exact local_integral (segment_herm hk hv _) (hs _) hl' (by norm_num)
  · refine left_supported (filter_cont hk hv) (fun t => ?_) _
    rw [filterPath,genB,generator_B (segment_herm hk hv _)]
    exact support_iff_miss.mpr fun x hx a b =>
      (support_iff_miss.mp (local_integral (segment_herm hk hv _) (hs _) hl'
        (by norm_num : |(1:ℝ)/2| ≤ 1/2)) x hx a b).neg_left

theorem restore_half {K V : Op ι} (hk : K.IsHermitian) (hv : V.IsHermitian) :
    boltz (1/2) (K+V) = spin K V * boltz (1/2) K * restore K V := by
  simpa only [one_smul,reflect_flow (genB_cont hk hv),spin,restore,filterPath] using! cut_factor hk hv 1

theorem scaled_half (β : ℝ) (D : Interaction d) :
    boltz (β/2) (energy D) = boltz (1/2) (energy (scaled D β)) := by
  rw [scaled_energy,boltz,boltz,smul_smul,show -(1/2:ℝ)*β = -(β/2) by ring]

theorem gram_rotation (U : Matrix.unitaryGroup ι ℂ) {X Y : Op ι}
    (he : X = (U : Op ι) * Y) : zGram (rotate U X) = zGram Y := by
  have h₁ : (U : Op ι)ᴴ * (U : Op ι) = 1 := U.property.1
  have h₂ : (U : Op ι) * (U : Op ι)ᴴ = 1 := U.property.2
  rw [he,rotate,Unitary.conjStarAlgAut_star_apply,Matrix.star_eq_conjTranspose,← mul_assoc,h₁,
    one_mul,zGram,zGram,conjTranspose_mul,mul_assoc,← mul_assoc (U : Op ι),h₂,one_mul]

/- Uniformly supported sector halves, to be instantiated by the angular lists. -/
structure Base (g : Mesh L n h) (e : Sites (Torus L)) where
  K : Torus n → Alg e
  herm : ∀ i, (K i).IsHermitian
  supp : ∀ i, Supported e (vertex g i) (K i)

variable (g : Mesh L n h) (F : Interaction e)

def ground := energy (stage F (vertex g) 0)
def removed := ∑ i, wall F (vertex g i)
def stepH (s : ℝ) := ground g F + (1-s) • removed g F
def uncut := filterPath (ground g F) (removed g F)
def perU := spin (ground g F) (removed g F)

def root (i : Torus n) := -wall F (vertex g i)
def perGen (i : Torus n) (s : ℝ) :=
  projectOnto e (shellAt g i) (cutIntegral (1/2) (stepH g F s) (root g F i))
def summed (s : ℝ) := ∑ i, perGen g F i s
def perPatch (i : Torus n) := leftFlow (perGen g F i) 1

theorem ground_herm : (ground g F).IsHermitian := energy_hermitian _
theorem removed_herm : (removed g F).IsHermitian := by
  unfold removed Matrix.IsHermitian
  rw [conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => (part_herm F _).eq

theorem step_herm (s : ℝ) : (stepH g F s).IsHermitian :=
  segment_herm (ground_herm g F) (removed_herm g F) _

theorem root_total : ∑ i, root g F i = -removed g F := by
  rw [removed,← Finset.sum_neg_distrib]
  rfl

theorem cut_neg {X : Op ι} (hx : X.IsHermitian) (Y : Op ι) :
    cutIntegral (1/2) X (-Y) = -cutIntegral (1/2) X Y := by
  apply (rotate hx.eigenvectorUnitary).injective
  change rotate hx.eigenvectorUnitary _ = rotate hx.eigenvectorUnitary _
  ext i j
  simp only [map_neg,Matrix.neg_apply,generator_entry hx _ i j (by norm_num : |(1:ℝ)/2| ≤ 1/2),mul_neg]

theorem uncut_eq (s : ℝ) :
    uncut g F s = ∑ i, cutIntegral (1/2) (stepH g F s) (root g F i) := by
  rw [← cut_sum (step_herm g F s) _ (by norm_num : |(1:ℝ)/2| ≤ 1/2),
    root_total,cut_neg (step_herm g F s)]
  exact generator_B (step_herm g F s) _

theorem per_cont (i : Torus n) : Continuous (perGen g F i) := by
  have h : Continuous (stepH g F) := by unfold stepH; fun_prop
  exact (projectOnto _ _).continuous.comp (cut_integral_cont h (step_herm g F) _
    (by norm_num : |(1:ℝ)/2| ≤ 1/2))

theorem summed_cont : Continuous (summed g F) :=
  continuous_finsetSum _ (fun i _ => per_cont g F i)

theorem per_sup (i : Torus n) (s : ℝ) : Supported e (blockAt g i) (perGen g F i s) :=
  supported_mono (shell_inc g i) (project_support _ _)

theorem per_local (i : Torus n) (s : ℝ) :
    Supported e (blockAt g i) (leftFlow (perGen g F i) s) :=
  left_supported (per_cont g F i) (per_sup g F i) s

theorem per_word (hh : 0 < h) (s : ℝ) :
    leftFlow (summed g F) s = word (fun i => leftFlow (perGen g F i) s) :=
  word_flow (per_cont g F) (per_sup g F) (block_sep hh g) s

end TwoD.X
