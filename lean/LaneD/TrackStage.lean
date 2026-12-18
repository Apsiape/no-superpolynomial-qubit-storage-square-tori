import LaneD.TrackEcho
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
variable [Nonempty ι] {H V : Op ι} {s t r E : ℝ}

theorem full_V (h : Corridor H K V s M) : ‖kick H s V‖ ≤ 2*M+1 := by
  have h0 := h.there 0 ⟨le_rfl,zero_le_one⟩ s ⟨h.pos,le_rfl⟩
  have h1 := h.there 1 ⟨zero_le_one,le_rfl⟩ s ⟨h.pos,le_rfl⟩
  have e : kick H s V =
      kick H s (H-(K+(0:ℝ) • V)) - kick H s (H-(K+(1:ℝ) • V)) := by
    rw [← move_real,← move_real,← move_real,← move_sub,zero_smul,one_smul,add_zero]
    congr 1; abel
  rw [e]
  exact (norm_sub_le _ _).trans ((add_le_add h0 h1).trans (by linarith))

def evolutionPrice (s M : ℝ) := (2*M+1)*wall s M + wall s M * (1 + (2*M+1)*wall s M^2)

theorem evolutionPrice_pos (s : ℝ) (hm : 0 ≤ M) : 0 < evolutionPrice s M := by
  have := wall_pos s M;unfold evolutionPrice; positivity

theorem track_evolution (h : Corridor H K V s M) (hz : z.re = s) (hr : 0 ≤ r) (he : 0 ≤ E)
    (ha : StageError H K V z Q r E) (ht : t ∈ Icc (0:ℝ) 1) (u : ℝ) :
    Tracked z H Q (evolve (K+t • V) V u) (evolutionPrice s M * E * exp ((r+1)*|u|)) := by
  have hk := segment_herm h.base h.term t
  have h1 := track_echo h hz hr he ha ht (-u)
  have h2 := track_echo_back h hz hr he ha ht (-u)
  rw [abs_neg] at h1 h2
  have hw := wall_echo h ht (-u)
  have hm := h.cost
  have hv : ‖move H z (evolve H V u)‖ ≤ 2*M+1 := by
    rw [move_cost h.full hz,kick_evolve,evolve_norm h.full]
    exact full_V h
  have hv' : Tracked z H Q (evolve H V u) (E * exp ((r+1)*|u|)) :=
    track_mono (ha.1 u) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _))) he)
  have h3 := track_unit (by positivity : 0 < 2*M+1) (unitary_bound (echo_unitary hk h.full _)) hv h2 hv'
  have h4 : ‖echo (K+t • V) H (-u) * evolve H V u‖ ≤ 2*M+1 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (unitary_bound (echo_unitary hk h.full _))).trans (by
        rw [evolve_norm h.full]
        have h0 : Corridor H K V 0 M :=
          ⟨h.full,h.base,h.term,le_rfl,h.cost,
            fun w a v b => h.localV w a v ⟨b.1,b.2.trans h.pos⟩,
            fun w a v b => h.there w a v ⟨b.1,b.2.trans h.pos⟩,
            fun w a v b => h.back w a v ⟨b.1,b.2.trans h.pos⟩⟩
        simpa only [← move_real,Complex.ofReal_zero,move_zero] using full_V h0))
  rw [transport H]
  apply track_mono (track_product (by positivity : 0 < 2*M+1) (wall_pos s M) h4
    ((move_cost h.full hz _).le.trans hw.1) h3 h1)
  unfold evolutionPrice
  apply le_of_eq
  ring

def cutPrice (s M r : ℝ) := wall s M * (evolutionPrice s M * kernelCost 0 (r+1))

theorem cutPrice_nn (s : ℝ) (hm : 0 ≤ M) (r : ℝ) : 0 ≤ cutPrice s M r :=
  mul_nonneg (wall_pos _ _).le (mul_nonneg (evolutionPrice_pos _ hm).le (kernelCost_nn _ _))

theorem track_U (h : Corridor H K V s M) (hz : z.re = s) (hr : 0 ≤ r) (he : 0 ≤ E)
    (ha : StageError H K V z Q r E) :
    Tracked z H Q (leftFlow (genA K V) 1) (cutPrice s M r * E) := by
  have hu (t : ℝ) : leftFlow (genA K V) t ∈ unitary (Op ι) := cut_unitary h.base h.term t
  refine track_mono (track_path hu (left_zero _) (left_deriv (genA_cont h.base h.term)) 1
    (wall_pos s M) (K := H) (z := z) (Q := Q)
    (fun x hx => (move_cost h.full hz _).le.trans (wall_left h (by simpa using hx)))
    (M := evolutionPrice s M * E * kernelCost 0 (r+1)) ?_) ?_
  · intro x hx
    exact track_cut_gen (segment_herm h.base h.term x)
      (mul_nonneg (evolutionPrice_pos _ h.cost).le he)
      (track_evolution h hz hr he ha (by simpa using hx))
  · rw [abs_one,cutPrice]; exact le_of_eq (by ring)

end TwoD.D
