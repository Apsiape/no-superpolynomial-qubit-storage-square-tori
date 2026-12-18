import LaneB.Velocity
import LaneB.Turn
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

variable {L : ℕ} {e : Sites (Torus L)} {d₀ z : ℕ} {r J : ℝ}

def truncate (s : Finset (Torus L)) (j : ℕ) (X : Alg e) := averageOut (ballOn s j)ᶜ X

theorem trunc_supported (s : Finset (Torus L)) (j : ℕ) (X : Alg e) :
    Supported e (ballOn s j) (truncate s j X) := by
  simpa only [compl_compl,truncate] using avg_support (ballOn s j)ᶜ X

theorem locality_path {s : Finset (Torus L)} {f : ℝ → Alg e} {a b K q : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b)) (hq : 0 ≤ q)
    (cuts : Finset ℝ) (hh : ∀ t ∈ Set.Ioo a b, t ∉ cuts →
      ∃ h : Interaction e, Velocity h (spatial s q) K ∧
        HasDerivAt f (Complex.I • bracket (energy h) (f t)) t)
    (hs : Supported e s (f a)) (hd : ∀ x, e.dim x ≤ d₀) (j : ℕ) :
    ‖f b - truncate s j (f b)‖ ≤ 2*(d₀:ℝ)^2 * s.card * ‖f a‖ *
      Real.exp (K*(b-a)-q*j) := by
  let w := spatial s q
  have hw : ∀ x, 0 ≤ w x := fun _ => (Real.exp_pos _).le
  have hi := weighted_initial hs w (fun x hx => by simp [w,spatial,dist_mem hx]) hd
  have hg := (weighted_growth hab hf w hw cuts hh).trans
    (mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le)
  let l : ℕ := if s.Nonempty then j else 0
  have hout (x : Torus L) (hx : x ∈ (ballOn s j)ᶜ) : Real.exp (q*l) ≤ w x := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hq
    apply Nat.cast_le.mpr
    by_cases hn : s.Nonempty
    · rw [show l = j from ite_eq_left hn]
      exact (lt_of_not_ge (fun h => Finset.mem_compl.mp hx ((ball_iff hn x j).mpr h))).le
    · simp [l,hn]
  have he := (weighted_truncate hw _ _ (Real.exp_pos _).le hout (f b)).trans hg
  unfold truncate
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (q*l))).mp
  apply he.trans_eq
  rw [mul_left_comm, ← Real.exp_add]
  by_cases hn : s.Nonempty
  · rw [show l = j from ite_eq_left hn,add_sub_cancel]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

theorem locality_time {s : Finset (Torus L)} {f : ℝ → Alg e} {a b q : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b)) (hq : 0 ≤ q)
    (cuts : Finset ℝ) (hh : ∀ t ∈ Set.Ioo a b, t ∉ cuts →
      ∃ h : Interaction e, Sheet d₀ r J z h ∧
        HasDerivAt f (Complex.I • bracket (energy h) (f t)) t)
    (hs : Supported e s (f a)) (hd : ∀ x, e.dim x ≤ d₀) (j : ℕ) :
    ‖f b - truncate s j (f b)‖ ≤ 2*(d₀:ℝ)^2 * s.card * ‖f a‖ *
      Real.exp (speed (boxBounds 2 d₀ r J z 1) q r*(b-a)-q*j) := by
  refine locality_path hab hf hq cuts ?_ hs hd j
  intro t ht hc
  obtain ⟨h,hH,he⟩ := hh t ht hc
  exact ⟨h,velocity_sheet hH s hq,he⟩

theorem locality_turn {q : ℝ} (hq : 0 ≤ q) {h : Interaction e} (hh : Sheet d₀ r J z h)
    {s : Finset (Torus L)} {X : Alg e} (hs : Supported e s X) (j : ℕ) (t : ℝ) :
    ‖turn (energy h) t X - truncate s j (turn (energy h) t X)‖ ≤
      2*(d₀:ℝ)^2 * s.card * ‖X‖ * Real.exp (speed (boxBounds 2 d₀ r J z 1) q r*|t|-q*j) := by
  let a : ℝ := if 0 ≤ t then 1 else -1
  have ha : |a| ≤ 1 := by unfold a; split <;> simp
  have he : t = a * |t| := by
    dsimp [a]
    split
    · simp [abs_of_nonneg ‹_›]
    · simp [abs_of_neg (lt_of_not_ge ‹_›)]
  let f := evolve (energy (scaled h a)) X
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun u => (evolve_deriv _ _ u).continuousAt
  have h0 : f 0 = X := evolve_zero _ _
  have ht : turn (energy h) t X = f |t| := by
    rw [turn_evolve (energy_hermitian h)]
    unfold f
    rw [scaled_energy, ← evolve_change, ← he]
  have hpath := locality_time (abs_nonneg t) hf.continuousOn hq ∅
    (fun u _ _ => ⟨scaled h a, scaled_sheet hh ha, evolve_deriv _ _ u⟩)
    (show Supported e s (f 0) by rwa [h0]) (fun x => (hh.1 x).1) j
  rw [ht]
  simpa only [h0,sub_zero] using hpath

theorem locality (d₀ : ℕ) (r J : ℝ) (z : ℕ) (q : ℝ) (hq : 0 < q) :
    ∃ C v : ℝ, ∀ (L : ℕ) (e : Sites (Torus L)) (h : Interaction e), Sheet d₀ r J z h →
    ∀ s X, Supported e s X → ∀ j t, ∃ Y, Supported e (ballOn s j) Y ∧
      ‖turn (energy h) t X - Y‖ ≤ C*s.card*‖X‖*Real.exp (v*|t|-q*j) := by
  refine ⟨2*(d₀:ℝ)^2,speed (boxBounds 2 d₀ r J z 1) q r,?_⟩
  intro L e h hh s X hs j t
  exact ⟨_,trunc_supported _ _ _,locality_turn hq.le hh hs j t⟩

end TwoD.B
