import LaneX.Condition
import LaneB.JointGain
import LaneB.Perimeter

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

open Real
set_option maxHeartbeats 1000000

def strength (A : ℝ) := 8*(A+20)
def attenuation (A : ℝ) := 200*(strength A + 50)
def driftSpeed (d₀ : ℕ) (r J : ℝ) (z : ℕ) (A : ℝ) :=
  speed (boxBounds 2 d₀ r J z 1) (attenuation A) r
def fraction (d₀ : ℕ) (r J : ℝ) (z : ℕ) (A : ℝ) :=
  (|driftSpeed d₀ r J z A|+1)⁻¹
def cutoff (d₀ : ℕ) (r J : ℝ) (z : ℕ) (A : ℝ) (h : ℕ) :=
  fraction d₀ r J z A * h

def small (A : ℝ) (h : ℕ) := exp (-(strength A + 20)*h)
def gain (A : ℝ) (h : ℕ) := exp (-strength A*h)
def ceilingAt (h : ℕ) := exp (6*(h:ℝ))

structure Large (d₀ : ℕ) (r J : ℝ) (z h : ℕ) : Prop where
  size : 200 ≤ h
  radius : ⌈r⌉₊ ≤ h/100
  dims : 4*(d₀:ℝ)^2 ≤ exp h
  weights : z*|J| ≤ exp h
  moment : nearMass (1/2) ≤ exp h

theorem large_eventually (d₀ : ℕ) (r J : ℝ) (z : ℕ) :
    ∀ᶠ h : ℕ in atTop, Large d₀ r J z h := by
  have aux (a : ℝ) : ∀ᶠ h : ℕ in atTop, a ≤ exp h := by
    filter_upwards [eventually_ge_atTop ⌈a⌉₊] with h hh
    exact (Nat.le_ceil a).trans ((Nat.cast_le.mpr hh).trans
      (by linarith [Real.add_one_le_exp (h:ℝ)]))
  filter_upwards [eventually_ge_atTop (200:ℕ),eventually_ge_atTop (100*⌈r⌉₊),
    aux (4*(d₀:ℝ)^2),aux (z*|J|),aux (nearMass (1/2))] with h h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁,by omega,h₃,h₄,h₅⟩

variable {N T : ℝ}

theorem cutoff_le : cutoff d₀ r J z A h ≤ h := by
  unfold cutoff fraction
  exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (by simp [abs_nonneg]))

theorem short_time (ht : |T| ≤ cutoff d₀ r J z A h) :
    driftSpeed d₀ r J z A * |T| ≤ h := by
  let v := driftSpeed d₀ r J z A
  have he : v ≤ |v|+1 := by linarith [le_abs_self v]
  calc
    _ ≤ (|v|+1)*|T| := mul_le_mul_of_nonneg_right he (abs_nonneg T)
    _ ≤ (|v|+1)*((|v|+1)⁻¹*h) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by rw [← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

theorem wall_price (hs : Sheet d₀ r J z F) (hl : Large d₀ r J z h)
    (hn : volume L ≤ exp (5*(h:ℝ))) (s : Finset (Torus L)) : ‖wall F s‖ ≤ ceilingAt h := by
  apply (wall_bound hs s).trans
  apply (mul_le_mul hl.weights hn (by unfold volume; positivity) (exp_pos _).le).trans_eq
  rw [ceilingAt,← Real.exp_add]
  congr 1
  ring

theorem short_local (hs : Sheet d₀ r J z F) (hl : Large d₀ r J z h)
    (ha : 1 ≤ A) (hn : volume L ≤ exp (5*(h:ℝ)))
    (ht : |T| ≤ cutoff d₀ r J z A h) {X : Alg e} {s E : Finset (Torus L)}
    (hx : Supported e s X) (hx' : ‖X‖ ≤ ceilingAt h)
    (hd : Disjoint (ballOn s (h/100)) E) :
    ‖evolve (energy F) X T - averageOut E (evolve (energy F) X T)‖ ≤ small A h := by
  have hr : 0 ≤ attenuation A := by unfold attenuation strength; linarith
  apply (boundary_locality hs hr hx hd T).trans
  let v := driftSpeed d₀ r J z A
  have hs' := (card_volume s).trans hn
  have he : v*|T| ≤ h := short_time ht
  have hp : (h:ℝ) ≤ 200*(↑(h/100:ℕ):ℝ) := by
    exact_mod_cast (show h ≤ 200*(h/100) by have := hl.size; omega)
  have hu := mul_le_mul_of_nonneg_left hp (show 0 ≤ strength A+50 by unfold strength; linarith)
  change 2*(2*(d₀:ℝ)^2 * s.card * ‖X‖ * exp (v*|T|-attenuation A*↑(h/100:ℕ))) ≤ _
  rw [show ∀ a b c d : ℝ, 2*(2*a*b*c*d) = (4*a)*b*c*d from fun _ _ _ _ => by ring]
  calc
    _ ≤ exp h * exp (5*h) * ceilingAt h * exp (v*|T|-attenuation A*↑(h/100:ℕ)) := by
      have := hl.dims
      unfold ceilingAt at *
      gcongr
    _ ≤ _ := by
      unfold ceilingAt small attenuation
      simp only [← Real.exp_add,Real.exp_le_exp]
      linarith [Nat.cast_nonneg (α := ℝ) h]

theorem joint_price (_ha : 1 ≤ A) (hl : Large d₀ r J z h) {k : ℕ}
    (hk : (k:ℝ) ≤ exp (5*h)) (ht : T ≤ cutoff d₀ r J z A h) :
    jointCost k T (small A h) ≤ gain A h := by
  have hh : (200:ℝ) ≤ h := by exact_mod_cast hl.size
  have hc : 4 ≤ exp h := by linarith [Real.add_one_le_exp (h:ℝ)]
  have hT := (ht.trans cutoff_le).trans (by linarith [Real.add_one_le_exp (h:ℝ)] : (h:ℝ) ≤ exp h)
  unfold jointCost small gain
  apply (mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ (k:ℝ)*(4*exp (-(strength A+20)*h)))).trans
  calc
    _ ≤ exp (5*h) * (exp h * exp (-(strength A+20)*h)) * exp h := by gcongr
    _ ≤ _ := by simp only [← Real.exp_add,Real.exp_le_exp]; linarith

theorem mark_smallness (ha : 1 ≤ A) (hl : Large d₀ r J z h) {k : ℕ}
    (hk : (k:ℝ) ≤ exp (5*h)) :
    exp (A*h)*Real.sqrt (2*gain A h)*k ≤ 1 := by
  have hh : (200:ℝ) ≤ h := by exact_mod_cast hl.size
  have hc : 2 ≤ exp h := by linarith [Real.add_one_le_exp (h:ℝ)]
  have hq : 0 ≤ gain A h := (exp_pos _).le
  apply le_of_sq_le_sq _ zero_le_one
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),one_pow]
  calc
    _ ≤ exp (A*h)^2 * (exp h * gain A h) * exp (5*h)^2 := by gcongr
    _ ≤ 1 := by
      unfold gain strength
      simp only [pow_two,← Real.exp_add,Real.exp_le_one_iff]
      nlinarith

theorem small_le (ha : 1 ≤ A) (h : ℕ) : small A h ≤ ceilingAt h := by
  unfold small ceilingAt strength
  rw [Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end TwoD.X
