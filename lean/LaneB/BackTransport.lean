import LaneB.GramComm
import LaneB.Locality
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {L : ℕ} {e : Sites (Torus L)} {d₀ z : ℕ} {r J q : ℝ}

theorem evolve_weight {h : Interaction e} (hh : Sheet d₀ r J z h)
    (s : Finset (Torus L)) (hq : 0 ≤ q) (X : Alg e) (t : ℝ) :
    weighted (spatial s q) (evolve (energy h) X t) ≤
      weighted (spatial s q) X * Real.exp (speed (boxBounds 2 d₀ r J z 1) q r * |t|) := by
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
  have ht : evolve (energy h) X t = f |t| := by
    unfold f
    rw [scaled_energy,← evolve_change,← he]
  have hg := weighted_growth (abs_nonneg t) hf.continuousOn (spatial s q)
    (fun x => (Real.exp_pos _).le) ∅ (fun u _ _ =>
      ⟨scaled h a,velocity_sheet (scaled_sheet hh ha) s hq,evolve_deriv _ _ u⟩)
  rw [ht]
  simpa only [h0,sub_zero] using hg

theorem echo_back {A B : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian) (U : Op ι) (t : ℝ) :
    (echo A B t)ᴴ * U * echo A B t = evolve B (evolve A U t) (-t) := by
  rw [echo_adj ha hb]
  simp only [echo,evolve,neg_neg,mul_assoc]

def doubleSpeed (d₀ : ℕ) (r J : ℝ) (z : ℕ) (q : ℝ) :=
  2 * speed (boxBounds 2 d₀ r J z 1) q r

theorem back_ball {h k : Interaction e} (hh : Sheet d₀ r J z h)
    (hk : Sheet d₀ r J z k) (hq : 0 ≤ q) (x : Torus L) (a b : Local e x)
    (j : ℕ) (t : ℝ) :
    let U := unitAt e x a b
    let Q := echo (energy h) (energy k) t
    let X := Qᴴ * U * Q
    ‖X - truncate {x} j X‖ ≤ 2*(d₀:ℝ)^2 *
      Real.exp (-q*j) * Real.exp (doubleSpeed d₀ r J z q * |t|) := by
  intro U Q X
  let w := spatial ({x} : Finset (Torus L)) q
  let v := speed (boxBounds 2 d₀ r J z 1) q r
  have hw : ∀ y, 0 ≤ w y := fun _ => (Real.exp_pos _).le
  have hi : weighted w U ≤ 2*(d₀:ℝ)^2 := by
    apply (weighted_initial (unit_supported x a b) w (fun y hy => by
      simp [w,spatial,dist_mem hy]) (fun y => (hh.1 y).1)).trans
    simp only [Finset.card_singleton,Nat.cast_one,mul_one]
    exact mul_le_of_le_one_right (by positivity) (unit_norm _ _ _)
  have hX : weighted w X ≤ 2*(d₀:ℝ)^2 * Real.exp (v*|t|) * Real.exp (v*|t|) := by
    unfold X Q
    rw [echo_back (energy_hermitian h) (energy_hermitian k)]
    apply (evolve_weight hk _ hq _ _).trans
    rw [abs_neg]
    exact mul_le_mul_of_nonneg_right ((evolve_weight hh _ hq _ _).trans
      (mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le)) (Real.exp_pos _).le
  have hout (y : Torus L) (hy : y ∈ (ballOn {x} j)ᶜ) : Real.exp (q*j) ≤ w y := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hq
    apply Nat.cast_le.mpr
    exact (lt_of_not_ge (fun h => Finset.mem_compl.mp hy
      ((ball_iff (Finset.singleton_nonempty x) y j).mpr h))).le
  have he := (weighted_truncate hw _ _ (Real.exp_pos _).le hout X).trans hX
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (q*j))).mp
  apply he.trans_eq
  rw [neg_mul,Real.exp_neg,show doubleSpeed d₀ r J z q * |t| = v*|t|+v*|t| by
    unfold doubleSpeed v;ring,Real.exp_add]
  field_simp


end TwoD.B
