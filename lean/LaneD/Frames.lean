import LaneD.FramedFlow
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {K X Y : Op ι} {Q : Op (ι × κ)} {z : ℂ} {p q M N : ℝ}

open Real
variable {H J V : Op ι} {s t : ℝ}

def betweenFrame (H K : Op ι) (s : ℝ) (A : Op ι) := boltz (-s) H * A * boltz s K

theorem between_product (H J K X Y : Op ι) (s : ℝ) :
    betweenFrame H K s (X * Y) = betweenFrame H J s X * betweenFrame J K s Y := by
  simp only [betweenFrame,mul_assoc,← mul_assoc (boltz s J) (boltz (-s) J),boltz_pair,one_mul]

theorem between_change (H J K X : Op ι) (s : ℝ) :
    kick H s X = ratioFlow H J s * betweenFrame J K s X * ratioFlow K H s := by
  simp only [betweenFrame,kick,ratioFlow,mul_assoc,← mul_assoc (boltz s J) (boltz (-s) J),
    ← mul_assoc (boltz s K) (boltz (-s) K),boltz_pair,one_mul]

theorem kick_wave (H : Op ι) (s t : ℝ) : kick H s (B.wave H t) = B.wave H t := by
  rw [← move_real,B.wave_eq,move,← ce_add,← ce_add]
  congr 1
  ring

theorem evolve_move (H X : Op ι) (t : ℝ) :
    evolve H X t = move H ((t:ℂ)*Complex.I) X := by
  rw [evolve,B.wave_eq,B.wave_eq,Complex.ofReal_neg,neg_mul,move]

theorem kick_evolve (H X : Op ι) (s t : ℝ) :
    kick H s (evolve H X t) = evolve H (kick H s X) t := by
  rw [← move_real,← move_real,evolve_move,evolve_move,move_swap]

theorem kick_cut {H : Op ι} (hh : H.IsHermitian) {y : ℝ} (hy : |y| ≤ 1/2)
    (h : ‖kick H s V‖ ≤ M) :
    ‖kick H s (cutIntegral y H V)‖ ≤ M * kernelCost y 0 := by
  rw [← move_real]
  apply cut_bound hh hy (moveMap H s) ((norm_nonneg _).trans h)
  intro u
  change ‖move H s (evolve H V u)‖ ≤ _
  rwa [move_real,kick_evolve,evolve_norm hh,zero_mul,Real.exp_zero,mul_one]

theorem three_cost {A B C : Op ι} {a b c : ℝ}
    (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) (hc : ‖C‖ ≤ c) :
    ‖A*B*C‖ ≤ a*b*c :=
  (norm_mul_le _ _).trans (mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)))
    hc (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans ha) ((norm_nonneg _).trans hb)))

structure Corridor (H K V : Op ι) (s M : ℝ) : Prop where
  full : H.IsHermitian
  base : K.IsHermitian
  term : V.IsHermitian
  pos : 0 ≤ s
  cost : 0 ≤ M
  localV : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc 0 s, ‖kick (K+t • V) u V‖ ≤ M
  there : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc 0 s, ‖kick H u (H-(K+t • V))‖ ≤ M
  back : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc 0 s, ‖kick (K+t • V) u (K+t • V-H)‖ ≤ M

def kernelPair := kernelCost 0 0 + kernelCost (1/2) 0

def wall (s M : ℝ) := exp (M*s) * exp (s*M + M * kernelPair) * exp (M*s)

theorem wall_pos (s M : ℝ) : 0 < wall s M := by unfold wall;positivity

theorem kernelPair_nn : 0 ≤ kernelPair := add_nonneg (kernelCost_nn _ _) (kernelCost_nn _ _)

theorem wall_ge (hs : 0 ≤ s) (hm : 0 ≤ M) : 1 ≤ wall s M := by
  have := kernelPair_nn
  rw [wall,← Real.exp_add,← Real.exp_add]
  exact Real.one_le_exp_iff.mpr (by positivity)

variable [Nonempty ι]

theorem corridor_bound (h : Corridor H K V s M) {u v : ℝ}
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (hx : ‖betweenFrame (K+u • V) (K+v • V) s X‖ ≤ exp (s*M + M*kernelPair)) :
    ‖kick H s X‖ ≤ wall s M := by
  rw [between_change H (K+u • V) (K+v • V)]
  exact three_cost (ratioFlow_bound h.pos (h.there u hu)) hx (ratioFlow_bound h.pos (h.back v hv))

theorem corridor_A (h : Corridor H K V s M) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖kick (K+t • V) s (genA K V t)‖ ≤ M * kernelPair := by
  have hk := segment_herm h.base h.term t
  rw [genA,generator_A hk]
  exact (kick_cut hk (by norm_num : |(0:ℝ)| ≤ 1/2)
    (h.localV t ht s ⟨h.pos,le_rfl⟩)).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (kernelCost_nn _ _)) h.cost)

theorem corridor_B (h : Corridor H K V s M) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖kick (K+t • V) s (genB K V t)‖ ≤ M * kernelPair := by
  have hk := segment_herm h.base h.term t
  rw [genB,generator_B hk,kick_neg,norm_neg]
  exact (kick_cut hk (by norm_num : |(1/2:ℝ)| ≤ 1/2)
    (h.localV t ht s ⟨h.pos,le_rfl⟩)).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (kernelCost_nn _ _)) h.cost)

end TwoD.D
