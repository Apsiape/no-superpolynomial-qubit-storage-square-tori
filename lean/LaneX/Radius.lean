import LaneX.Density
import LaneB.Rooted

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
set_option maxHeartbeats 750000

def countBox (r : ℝ) (j : ℕ) := (2*(2*j+⌈r⌉₊)+1)^2

theorem area_le {u : ℕ} {s : Finset (Torus L)}
    (hs : ∀ x ∈ s, ∀ y ∈ s, torusDist x y ≤ u) : s.card ≤ (2*u+1)^2 := by
  let a : Torus L → Fin 2 → Fin L := fun x => ![x.1,x.2]
  have ha : Function.Injective a := fun _ _ he =>
    Prod.ext (congrFun he 0) (congrFun he 1)
  apply box_card a ha
  intro x hx y hy k
  have ht := hs x hx y hy
  fin_cases k
  · exact (le_max_left ..).trans ht
  · exact (le_max_right ..).trans ht

theorem ball_width (hs : Sheet d₀ r J z F) (i : Fin F.count) (j : ℕ)
    (x : Torus L) (hx : x ∈ ballOn (F.supp i) j) (y : Torus L) (hy : y ∈ ballOn (F.supp i) j) :
    torusDist x y ≤ 2*j+⌈r⌉₊ := by
  obtain ⟨_,a,ha,h₁⟩ := Finset.mem_filter.mp hx
  obtain ⟨_,b,hb,h₂⟩ := Finset.mem_filter.mp hy
  have := sheet_dist hs ha hb
  have h₃ := TwoD.B.torus_triangle x a y
  have h₄ := TwoD.B.torus_triangle a b y
  rw [TwoD.B.torus_symm x a] at h₃
  omega

theorem ball_area (x : Torus L) (j : ℕ) : (ballOn {x} j).card ≤ (2*(2*j)+1)^2 := by
  apply area_le
  intro a ha b hb
  simp only [ballOn,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,
    exists_eq_left] at ha hb
  have ht := TwoD.B.torus_triangle a x b
  rw [TwoD.B.torus_symm a x] at ht
  omega

theorem shell_heads (hs : Sheet d₀ r J z F) (x : Torus L) (j : ℕ) :
    (Finset.univ.filter (fun i => x ∈ ballOn (F.supp i) j)).card ≤ countBox r j * z := by
  apply (touches_bound hs (s := ballOn {x} j) ?_).trans
  · exact Nat.mul_le_mul_right z ((ball_area x j).trans (by unfold countBox; gcongr; omega))
  · intro i hi
    obtain ⟨_,y,hy,hxy⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hi).2
    exact ⟨y,hy,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,Finset.mem_singleton_self _,
      (TwoD.B.torus_symm _ _).le.trans hxy⟩⟩

def areaCost (r : ℝ) := (2*(⌈r⌉₊:ℝ)+5)^2

theorem box_cost (r : ℝ) (j : ℕ) :
    (countBox r j:ℝ) ≤ areaCost r * exp (2*j) := by
  have he := Real.add_one_le_exp (j:ℝ)
  have h₁ : (0:ℝ) ≤ ⌈r⌉₊ := by positivity
  have ht : 2*(2*(j:ℝ)+⌈r⌉₊)+1 ≤ (2*(⌈r⌉₊:ℝ)+5)*exp j := by
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  unfold countBox areaCost
  push_cast
  rw [show exp (2*(j:ℝ)) = exp j ^ 2 by rw [two_mul,Real.exp_add,pow_two],← mul_pow]
  gcongr

def intensity (d₀ : ℕ) (r : ℝ) (C q : ℝ) :=
  exp (q*(⌈r⌉₊:ℝ)) * (4*(d₀:ℝ)^2*C)

def fan (d₀ : ℕ) (r : ℝ) (z : ℕ) (C q : ℝ) :=
  2 * (areaCost r * z * (areaCost r * intensity d₀ r C q))

theorem density_sum (d₀ : ℕ) (r : ℝ) (z : ℕ) {C Y : ℝ} (hc : 0 ≤ C) (hy : 0 ≤ Y)
    (q : ℝ) (m : ℕ) :
    (∑ j : Fin m, ((countBox r j.val*z:ℕ):ℝ) *
      ((countBox r j.val:ℝ)*(intensity d₀ r C q * exp (-5*j.val))*Y)) ≤
    fan d₀ r z C q * Y := by
  have ha : 0 ≤ areaCost r := by unfold areaCost; positivity
  have hi : 0 ≤ intensity d₀ r C q := by unfold intensity; positivity
  let a := areaCost r
  let b := intensity d₀ r C q
  have hu : (∑ j : Fin m, exp (-1*(j.val:ℝ))) ≤ 2 := by
    simpa only [Finset.sum_range] using exp_tail_sum (q := 1) le_rfl m
  calc
    _ ≤ ∑ j : Fin m, exp (-1*(j.val:ℝ)) * (a * z * (a*b)*Y) := by
      apply Finset.sum_le_sum
      intro j _
      rw [Nat.cast_mul]
      have hj := box_cost r j.val
      calc
        _ ≤ areaCost r * exp (2*j.val) * z *
            (areaCost r * exp (2*j.val) * (b * exp (-5*j.val))*Y) := by
          dsimp [b]
          gcongr
        _ = exp (2*j.val) * exp (2*j.val) * exp (-5*j.val) * (a * z * (a*b)*Y) := by
          unfold a
          ring
        _ = _ := by rw [← Real.exp_add,← Real.exp_add]; congr 2; ring
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      apply (mul_le_mul_of_nonneg_right hu (show 0 ≤ a * z * (a*b)*Y by
        dsimp [a,b]; positivity)).trans_eq
      unfold fan a b
      ring

theorem flux_box {w : Torus L → ℝ} (hw : ∀ y, 0 ≤ w y) {s : Finset (Torus L)}
    {y : Torus L} (_hy : y ∈ s) (hd : ∀ x, e.dim x ≤ d₀)
    {j : ℕ} (hc : s.card ≤ countBox r j) (ha : 0 ≤ C)
    (hv : ∀ x ∈ s, w x ≤ exp (q*(2*j+(⌈r⌉₊:ℝ))) * w y)
    {X : Alg e} (hx : ‖X‖ ≤ C * exp (-(2*q+5)*j)) :
    (∑ x, w x * if x ∈ s then 4*(e.dim x:ℝ)^2 * ‖X‖ else 0) ≤
      (countBox r j:ℝ) * (intensity d₀ r C q * exp (-5*j)) * w y := by
  have hy' := hw y
  have hi : 0 ≤ intensity d₀ r C q := by unfold intensity; positivity
  rw [← Finset.sum_subset (Finset.subset_univ s) (fun x _ h => by simp [h])]
  calc
    _ ≤ ∑ _x ∈ s, (intensity d₀ r C q * exp (-5*j)) * w y := by
      apply Finset.sum_le_sum
      intro x ht
      rw [ite_eq_left ht]
      have hd' : (e.dim x:ℝ) ≤ d₀ := Nat.cast_le.mpr (hd x)
      apply (mul_le_mul (hv x ht)
        (show 4*(e.dim x:ℝ)^2 * ‖X‖ ≤ 4*(d₀:ℝ)^2 * (C*exp (-(2*q+5)*j)) by gcongr)
        (by positivity) (by positivity)).trans_eq
      unfold intensity
      rw [show q*(2*j+(⌈r⌉₊:ℝ)) = q*⌈r⌉₊ + -5*j - (-(2*q+5)*j) by ring,
        Real.exp_sub,Real.exp_add]
      field_simp
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul, mul_assoc (countBox r j:ℝ)]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)

end TwoD.X
