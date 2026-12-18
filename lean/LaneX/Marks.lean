import LaneX.Short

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
set_option maxHeartbeats 1200000

variable {u T : ℝ} {i : Torus n} {X : Alg e}

def foreign (g : Mesh L n h) (i : Torus n) (j : Fin (otherCount i)) :=
  blockAt g (others i j)

theorem positive_marks (hs : Sheet d₀ r J z F) (hl : Large d₀ r J z h)
    (ha : 1 ≤ A) (hn : volume L ≤ exp (5*h)) (g : Mesh L n h)
    (hx : Supported e (blockAt g i) X) (hp : ‖X‖ ≤ ceilingAt h)
    (ht : 0 ≤ T) (ht' : T ≤ cutoff d₀ r J z A h) (I : Finset (Fin (otherCount i))) :
    ‖marked e (foreign g i) I (evolve (energy F) X T)‖ ≤ gain A h ^ I.card * ceilingAt h := by
  have hh : 0 < h := by have := hl.size; omega
  let w := fun j => buffer g (others i j)
  let K := stage F w 0
  let Y := fun j => wall F (w j)
  have hk : Sheet d₀ r J z K := stage_sheet hs w (by norm_num)
  have hr := hl.radius
  have hwa : apart F w := families_apart (g := g) hs hh (by omega) (others_inj i) (fun _ => le_rfl)
  have hd : energy F - energy K = ∑ j, Y j := sub_eq_iff_eq_add.mpr
    ((energy_split hwa).trans (add_comm _ _))
  have hi (j) : Supported e (w j)ᶜ X := by
    apply supported_mono _ hx
    intro x h'
    apply Finset.mem_compl.mpr
    intro h''
    have he := block_gap hh (others_ne i j) h'' (buffer_inc _ _ h')
    rw [TwoD.B.torus_refl] at he
    omega
  have hy (j k) (hne : k ≠ j) : Supported e (w k)ᶜ (Y j) :=
    supported_mono (strip_miss hr hh (fun he => hne (others_inj i he.symm)) g) (wall_local hs _)
  have hb : 0 ≤ small A h := (exp_pos _).le
  have he (s : ℝ) (hs' : s ∈ Set.Icc 0 T) (j) :
      ‖evolve (energy K) (Y j) s - averageOut (foreign g i j) (evolve (energy K) (Y j) s)‖ ≤
        small A h := by
    have ht'' : |s| ≤ cutoff d₀ r J z A h := by rw [abs_of_nonneg hs'.1]; exact hs'.2.trans ht'
    exact short_local hk hl ha hn ht'' (wall_local hs _) (wall_price hs hl hn _)
      (isolated_strip hr g _)
  have hj := gain_for_cuts (E := foreign g i) (V := w) (energy_hermitian K)
    (energy_hermitian F) (fun j _ => buffer_inc g _) (fun j _ => stage_decoupled F w j)
    (fun j _ => hi j) hd (fun j _ k _ => hy j k) ht hb (fun s h' j _ => he s h' j)
    I (Finset.subset_univ _)
  rw [Finset.card_univ,Fintype.card_fin] at hj
  have hm := joint_price ha hl (((Nat.cast_le.mpr (others_count i)).trans (nodes_le g hh)).trans hn) ht'
  have hj' : 0 ≤ jointCost (otherCount i) T (small A h) := by unfold jointCost; positivity
  exact hj.trans (mul_le_mul (pow_le_pow_left₀ hj' hm _) hp (norm_nonneg _) (pow_nonneg (hj'.trans hm) _))

theorem neg_evolve (K Y : Op ι) (t : ℝ) : evolve (-K) Y (-t) = evolve K Y t := by
  simp [evolve,wave,smul_neg,neg_smul]

theorem all_marks (hs : Sheet d₀ r J z F) (hl : Large d₀ r J z h)
    (ha : 1 ≤ A) (hn : volume L ≤ exp (5*h)) (g : Mesh L n h)
    (hx : Supported e (blockAt g i) X) (hp : ‖X‖ ≤ ceilingAt h)
    (ht : |T| ≤ cutoff d₀ r J z A h) (I : Finset (Fin (otherCount i))) :
    ‖marked e (foreign g i) I (evolve (energy F) X T)‖ ≤ gain A h ^ I.card * ceilingAt h := by
  rcases le_total 0 T with ht'|ht'
  · rw [abs_of_nonneg ht'] at ht
    exact positive_marks hs hl ha hn g hx hp ht' ht I
  · rw [abs_of_nonpos ht'] at ht
    have he := positive_marks (scaled_sheet hs (by norm_num : |(-1:ℝ)| ≤ 1)) hl ha hn
      g hx hp (neg_nonneg.mpr ht') ht I
    rwa [scaled_energy,neg_one_smul,neg_evolve] at he

theorem root_support (hs : Sheet d₀ r J z F) (g : Mesh L n h) (i : Torus n) :
    Supported e (strip (vertex g i) ⌈r⌉₊) (root g F i) :=
  support_iff_miss.mpr fun x hx a b =>
    (support_iff_miss.mp (wall_local hs _) x hx a b).neg_left

theorem step_realized (hs : Sheet d₀ r J z F) (hl : Large d₀ r J z h)
    (g : Mesh L n h) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    ∃ D : Interaction e, Sheet d₀ r J z D ∧ stepH g F u = energy D := by
  have hh := hl.size
  have hr := hl.radius
  have hp : |1-u| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hu.1,hu.2]
  exact ⟨stage F (vertex g) (1-u),stage_sheet hs _ hp,
    (stage_energy (vertices_apart hs (by omega) (by omega) g) _).symm⟩

theorem protect_root (hs : Sheet d₀ r J z F) (hl : Large d₀ r J z h)
    (ha : 1 ≤ A) (hA : 2*flowRate r J z ≤ A) (hn : volume L ≤ exp (5*h)) (g : Mesh L n h)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (i : Torus n) :
    ProtectedRoots e (leftFlow (summed g F) u) (cutoff d₀ r J z A h) (exp (A*h))
      (gain A h) (ceilingAt h) (small A h) (stepH g F u) (root g F i) (shellAt g i) := by
  have hh : 0 < h := by have := hl.size; omega
  obtain ⟨D,hD,hE⟩ := step_realized hs hl g hu
  rw [hE]
  have hm : ‖root g F i‖ ≤ ceilingAt h := by
    rw [root,norm_neg]
    exact wall_price hs hl hn _
  have hb := strip_inc hl.radius g i
  have hx := root_support hs g i
  have hx' : Supported e (blockAt g i) (root g F i) :=
    supported_mono (fun _ h' => shell_inc g i (hb (ball_intro h' _))) hx
  constructor
  · intro t ht
    exact short_local hD hl ha hn ht hx hm
      (Finset.disjoint_left.mpr fun _ he hg => Finset.mem_compl.mp hg (hb he))
  · let Y := fun j => leftFlow (perGen g F j) u
    have hy : ∀ j, Supported e (blockAt g j) (Y j) := fun j => per_local g F j u
    have hf : ∀ j, IsUnit (Y j) := fun j => left_unit (per_cont g F j) u
    have hc : ∀ j, ‖(Y j)⁻¹‖ * ‖Y j‖ ≤ exp (A*h) := per_condition hs hh g hu hA
    refine ⟨otherCount i,foreign g i,fun j => Y (others i j),Y i,
      (per_word g F hh u).trans (peel_word hh g hy i),hf i,hc i,
      fun j => hf _,fun j => hy _,fun j => hc _,?_,?_,?_,?_⟩
    · exact fun j k hjk => block_sep hh g _ _ (fun he => hjk (others_inj i he))
    · exact fun j => (block_sep hh g i _ (others_ne i j).symm).mono_left (shell_inc _ _)
    · exact fun t ht => all_marks hD hl ha hn g hx' hm ht
    · exact mark_smallness ha hl (((Nat.cast_le.mpr (others_count i)).trans (nodes_le g hh)).trans hn)

end TwoD.X
