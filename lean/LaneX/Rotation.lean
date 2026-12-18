import LaneX.Spins
import LaneX.Condition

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
set_option maxHeartbeats 1100000

def Angular (g : Mesh L n h) (F : Interaction e) (b : Base g e) :=
  ∀ i, ∃ p, ListCut F (b.K i) (angularV g F b i) p

def spinSpeed (d₀ : ℕ) (r J : ℝ) (z : ℕ) := fan d₀ r z (rotationPrice d₀ r J z 1) 1

theorem spinSpeed_nn : 0 ≤ spinSpeed d₀ r J z := by
  have hn : 0 ≤ rotationPrice d₀ r J z 1 := price_nonneg _ _ _ _ _ _
  unfold spinSpeed fan areaCost intensity
  positivity

def push (U X : Op ι) := U*X*Uᴴ

theorem push_mul (U V X : Op ι) : push (U*V) X = push U (push V X) := by
  simp only [push,conjTranspose_mul,mul_assoc]

theorem push_fixed {U X : Op ι} (hu : U ∈ Matrix.unitaryGroup ι ℂ) (hc : Commute U X) :
    push U X = X := by
  rw [push,hc.eq,mul_assoc,show U*Uᴴ = 1 from hu.2,mul_one]

theorem push_spin (hs : Sheet d₀ r J z F) {K V : Alg e} {p : Fin F.count → Prop}
    (hl : ListCut F K V p) (s : Finset (Torus L)) (X : Alg e) :
    weighted (spatial s 1) (push (spin K V) X) ≤
      weighted (spatial s 1) X * exp (spinSpeed d₀ r J z) := by
  obtain ⟨hk,hv⟩ := list_herm hl
  have hi : (spin K V)⁻¹ = (spin K V)ᴴ := Matrix.inv_eq_left_inv (spin_unitary hk hv).1
  rw [push,← hi]
  exact rapid_weight hs zero_le_one (price_nonneg _ _ _ _ _ _) (genA_cont hk hv)
    (gen_rapid hs hl zero_le_one) s X

theorem push_patch (hh : 0 < h) (g : Mesh L n h) (F : Interaction e)
    (b : Base g e) (x : Torus L) {X : Alg e} (hx : Supported e {x} X) :
    push (word (angularU g F b)) X = X ∨
      ∃ i, push (word (angularU g F b)) X = push (angularU g F b i) X := by
  let U := angularU g F b
  have hu (j) : U j ∈ Matrix.unitaryGroup (Config e) ℂ :=
    spin_unitary (b.herm j) (angular_herm g F b j)
  have hm (j) (hj : x ∉ vertex g j) : Commute (U j) X :=
    (supported_prod _ _ _ _ (angular_local g F b j).1 hx).2 (Finset.disjoint_singleton_right.mpr hj)
  by_cases ha : ∃ i, x ∈ vertex g i
  · obtain ⟨i,hi⟩ := ha
    right
    refine ⟨i,?_⟩
    let Y := fun j => U (others i j)
    have hc : Commute (word Y) X := by
      apply Commute.list_prod_left
      intro A ha
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
      exact hm _ (fun hj => Finset.disjoint_left.mp
        (vertex_sep hh g _ _ (others_ne i j).symm) hi hj)
    have hz : word U = U i * word Y := by
      have hw (a c) : Commute (U a) (U c) := by
        by_cases he : a = c
        · rw [he]
        exact (supported_prod _ _ _ _ (angular_local g F b a).1
          (angular_local g F b c).1).2 (vertex_sep hh g a c he)
      have he := product_perm hw (others_perm i)
      rw [List.map_cons,List.prod_cons,List.map_map] at he
      exact he
    change push (word U) X = _
    rw [hz,push_mul,push_fixed (word_unitary (fun j => hu (others i j))) hc]
  · left
    apply push_fixed (word_unitary hu)
    apply Commute.list_prod_left
    intro A ha'
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha'
    exact hm j (fun hj => ha ⟨j,hj⟩)

def testCost (d₀ : ℕ) (r J : ℝ) (z : ℕ) :=
  2*(d₀:ℝ)^2 * exp (spinSpeed d₀ r J z) * exp (spinSpeed d₀ r J z)

theorem testCost_nn : 0 ≤ testCost d₀ r J z := by unfold testCost; positivity

theorem rotated_weight (hs : Sheet d₀ r J z F) (hh : 0 < h) (hr : ⌈r⌉₊ ≤ h)
    {b : Base g e} (hb : Angular g F b) (x : Torus L) (a c : Local e x) :
    weighted (spatial {x} 1) (rotate (star (basis g F b)) (unitAt e x a c)) ≤
      testCost d₀ r J z := by
  let X := unitAt e x a c
  let U := basis g F b
  have hu : rotate (star U) X = push (U : Alg e) X := by
    rw [rotate,Unitary.conjStarAlgAut_star_apply,Unitary.coe_star,star_star]
    rfl
  have hi : weighted (spatial {x} 1) X ≤ 2*(d₀:ℝ)^2 := by
    apply (weighted_initial (unit_supported x a c) (spatial {x} 1)
      (fun y hy => by simp [spatial,dist_mem hy]) (fun y => (hs.1 y).1)).trans
    rw [Finset.card_singleton,Nat.cast_one,mul_one]
    exact mul_le_of_le_one_right (by positivity) (unit_norm _ _ _)
  have hw : weighted (spatial {x} 1) (push (word (angularU g F b)) X) ≤
      2*(d₀:ℝ)^2 * exp (spinSpeed d₀ r J z) := by
    rcases push_patch hh g F b x (unit_supported x a c) with he | ⟨i,he⟩
    · rw [show push (word (angularU g F b)) X = X from he]
      exact hi.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp spinSpeed_nn))
    · obtain ⟨p,hp⟩ := hb i
      rw [show push (word (angularU g F b)) X = push (angularU g F b i) X from he]
      exact (push_spin hs hp _ X).trans (mul_le_mul_of_nonneg_right hi (exp_pos _).le)
  rw [show rotate (star (basis g F b)) (unitAt e x a c) = push (basis g F b : Alg e) X from hu]
  change weighted _ (push (perU g F * word (angularU g F b)) X) ≤ _
  rw [push_mul]
  exact (push_spin hs (list_perimeter (vertices_apart hs hh hr g)) _ _).trans
    (mul_le_mul_of_nonneg_right hw (exp_pos _).le)

theorem rotating (hs : Sheet d₀ r J z F) (hh : 0 < h) (hr : ⌈r⌉₊ ≤ h)
    {b : Base g e} (hb : Angular g F b) :
    rotatingTests (basis g F b) h (testCost d₀ r J z * exp (-(h:ℝ))) := by
  intro x a c
  let Y := rotate (star (basis g F b)) (unitAt e x a c)
  refine ⟨truncate {x} h Y,trunc_supported _ _ _,?_⟩
  have hm : ∀ y ∈ (ballOn {x} h)ᶜ, exp (h:ℝ) ≤ spatial {x} 1 y := by
    intro y hy
    rw [spatial,one_mul,Real.exp_le_exp]
    apply Nat.cast_le.mpr
    exact (lt_of_not_ge (fun he => Finset.mem_compl.mp hy
      ((ball_iff (Finset.singleton_nonempty x) y h).mpr he))).le
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm]
  exact (weighted_truncate (fun y => (exp_pos _).le) _ _ (exp_pos _).le hm Y).trans
    (rotated_weight hs hh hr hb x a c)

theorem frame_rotation (hs : Sheet d₀ r J z F) (hβ : 0 < β) (hh : 0 < h) (hr : ⌈r⌉₊ ≤ h)
    {b : Base g e} (hb : Angular g (scaled F β) b)
    (hC : 4*(d₀:ℝ)^2*testCost d₀ r (β*J) z ≤ C) (hc : c ≤ 1) :
    RotationAt (raw g b F β) d₀ h C c := by
  have hp := testCost_nn (d₀ := d₀) (r := r) (J := β*J) (z := z)
  refine ⟨_,mul_nonneg hp (exp_pos _).le,rotating (scale_sheet hs hβ) hh hr hb,?_⟩
  have hv : 1 ≤ volume L := by
    have hL := (Nat.mul_pos g.count hh).trans_le (length_le g)
    unfold volume
    exact_mod_cast (show 1 ≤ L^2 from Nat.succ_le_of_lt (by positivity))
  have ha : 0 ≤ C := le_trans (by positivity) hC
  unfold islandScale
  calc
    _ = 2 * ((4*(d₀:ℝ)^2*testCost d₀ r (β*J) z)/4 * 1 * exp (-(h:ℝ))) := by ring
    _ ≤ _ := by
      have he : -(h:ℝ) ≤ -c*h := by nlinarith [Nat.cast_nonneg (α := ℝ) h]
      gcongr

end TwoD.X
