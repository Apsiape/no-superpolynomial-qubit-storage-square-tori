import LaneD.ShellCost
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.B TwoD.X
open TwoD.J (Mesh vertex volume)
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {F : Interaction e}
variable {d₀ z : ℕ} {r J β C q y : ℝ}

open Real
def rimH (g : Mesh L n h) (F : Interaction e) (i : Torus n) (t : ℝ) :=
  rimBase g F i + t • rimTerm g F i
def meshH (g : Mesh L n h) (F : Interaction e) (t : ℝ) :=
  ground g F + t • removed g F
def barGen (g : Mesh L n h) (F : Interaction e) (i : Torus n) (y t : ℝ) :=
  projectOnto e (shellAt g i) (cutIntegral y (meshH g F t) (rimTerm g F i))

def Thin (g : Mesh L n h) (F : Interaction e) (C : ℝ) : Prop :=
  ∀ i t, t ∈ Icc (0:ℝ) 1 → ∀ y : ℝ, y = 0 ∨ y = 1/2 →
    ‖cutIntegral y (rimH g F i t) (rimTerm g F i) - barGen g F i y t‖ ≤ exp (-C*h) ∧
    ‖cutIntegral y (meshH g F t) (rimTerm g F i) - barGen g F i y t‖ ≤ exp (-C*h)

theorem make_thin (hs : Sheet d₀ r J z F) (hh : 0 < h) (hr : ⌈r⌉₊ ≤ h/100)
    (hl : volume L ≤ exp h) (g : Mesh L n h) (hq : 0 ≤ q)
    (hc : ∀ y : ℝ, y = 0 ∨ y = 1/2 → shellCost d₀ r J z q y h ≤ exp (-C*h)) :
    Thin g F C := by
  intro i t ht y hy
  have hy' : |y| ≤ 1/2 := by rcases hy with rfl|rfl <;> norm_num
  have hr' := vertices_apart hs hh (by omega) g
  obtain ⟨D,hD,he⟩ := list_sheet hs (list_perimeter hr') ht
  have he' : meshH g F t = energy D := he
  obtain ⟨hd,hb⟩ := other_walls hs hh hr hl g i ht
  rw [he] at hd hb
  have ha : ((X.strip (vertex g i) ⌈r⌉₊).card:ℝ)*‖rimTerm g F i‖ ≤ localSize r J z h :=
    mul_le_mul ((card_volume _).trans hl) (rim_size hs hh g i) (norm_nonneg _) (exp_pos _).le
  have hk : (rimH g F i t).IsHermitian := segment_herm (rim_base_herm ..) (rim_herm ..) _
  have h1 := cut_offsite hq hy' hD hk (wall_local hs (vertex g i)) hd (strip_inc hr g i) ha hb
  have h2 := cut_projected hq hy' hD (wall_local hs (vertex g i)) (strip_inc hr g i) ha
  rw [barGen,he']
  have hg := (add_le_add h1 h2).trans (hc y hy)
  rw [norm_sub_rev] at hg
  exact ⟨(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans hg,
    (le_add_of_nonneg_left (norm_nonneg _)).trans hg⟩

def ThinReady (d₀ : ℕ) (r J : ℝ) (z : ℕ) (C : ℝ) (h : ℕ) : Prop :=
  ∀ {L n : ℕ} {e : Sites (Torus L)} {F : Interaction e}, Sheet d₀ r J z F →
    volume L ≤ exp h → ∀ g : Mesh L n h, Thin g F C

theorem thin_ready (d₀ : ℕ) (r J : ℝ) (z : ℕ) (hC : 0 ≤ C) :
    ∀ᶠ h in atTop, ThinReady d₀ r J z C h := by
  filter_upwards [shell_rate d₀ r J z 0 hC,shell_rate d₀ r J z (1/2) hC,
    eventually_ge_atTop (100*⌈r⌉₊+1)] with h h1 h2 hh
  intro L n e F hs hl g
  refine make_thin hs (by omega) (by omega) hl g (q := 200*(C+5)) (by positivity) ?_
  rintro y (rfl|rfl)
  · exact h1
  · exact h2

end TwoD.D
