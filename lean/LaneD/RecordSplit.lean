import LaneD.Controlled
import LaneJ.Patterns
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

open TwoD.J
attribute [local irreducible] TwoD.J.members
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}
variable {δ : ℝ} {A : Table e n}

variable {ω ρ : Op (Config e × κ)} {P : JointIdx n → PairState (Config e) κ}
  {α : ℝ}

def Repairs (h : ℕ) (α : ℝ) (ω ρ : Op (Config e × κ)) :=
  ∀ s, Pattern h islandCap s → ∃ E : Channel (Config e) (Config e),
    Uses sᶜ E ∧ Within α (amplify E.act ω) ρ

theorem repair_channel (hh : 0 < h) (hα : 0 ≤ α) (hw : IsState ω) (ht : IsState ρ)
    (hr : Repairs h α ω ρ) (g : Mesh L n h) (hn : 100 ∣ n) (b : Bool) (r : RecordVec n) :
    ∃ E : Channel (Config e) (Config e),
      Uses (survives g b (patternAt hn Finset.univ r)) E ∧
      Within (α + if flaggedAny r then 2 else 0) (amplify E.act ω) ρ := by
  by_cases hf : flaggedAny r
  · obtain ⟨E,he⟩ := eraser e (J.erased g b (patternAt hn Finset.univ r))
    rw [ite_eq_left hf]
    exact ⟨E,fun X => by rw [he]; exact B.avg_support _ _,
      within_mono (within_two (wide_state E hw) ht) (by linarith)⟩
  rw [ite_eq_right hf,add_zero]
  exact hr _ (good_patterns (hn := hn) g hh b (p := Finset.univ) (r := r)
    (fun i _ he => hf ⟨i,he⟩)).1

theorem loss_average {N : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1) (hn : (Fintype.card (GroupIdx n):ℝ) ≤ N)
    {f : RecordVec n → ℝ} {y : ℝ} (hf : ∀ r, |f r - y| ≤ α + if flaggedAny r then 2 else 0) :
    |(∑ r, law δ r * f r) - y| ≤ α + 2*(N*δ) := by
  have he : ∑ r : RecordVec n, law δ r * y = y := by rw [← Finset.sum_mul,law_sum,one_mul]
  conv_lhs => arg 1; rhs; rw [← he]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hl := whole_cost hd hu hn
  refine le_trans (b := ∑ r : RecordVec n, (law δ r * α +
    2 * (if flaggedAny r then law δ r else 0))) (Finset.sum_le_sum fun r _ => ?_) ?_
  · rw [← mul_sub,abs_mul,abs_of_nonneg (J.law_nonneg hd hu r)]
    refine (mul_le_mul_of_nonneg_left (hf r) (J.law_nonneg hd hu r)).trans ?_
    rw [mul_add]
    split <;> linarith
  rw [Finset.sum_add_distrib,← Finset.sum_mul,law_sum,one_mul,← Finset.mul_sum]
  linarith

theorem split_records (hp : Routed g hn δ ω P) (hw : IsState ω) (ht : IsState ρ)
    (hh : 0 < h) (hα : 0 ≤ α) (hr : Repairs h α ω ρ) :
    CanSplit (α + 2*(((L^2 : ℕ) : ℝ)*δ)) ρ := by
  choose Q hq hq' using repair_channel hh hα hw ht hr g hn
  choose C hc using pair_channels Q
  refine ⟨_,routed_state hp hw C,?_⟩
  intro b T hT
  rw [routed_action hp Q hq C hc,Complex.re_sum]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  refine loss_average hp.lo hp.hi (by exact_mod_cast mesh_count g hh) (fun r => ?_)
  simpa only [mass,sub_mul,trace_sub,Complex.sub_re] using hq' b r T hT

end TwoD.D
