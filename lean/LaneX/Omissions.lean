import LaneX.Growth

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
variable {a : Axes S} {u k : ℕ} {W : ChartTable d} {E P : ℝ → ℝ}
variable {w : Removal} {V : Alg d} {p : ℕ → Address → Prop}

def orientTerm (b : Bool) (X : Alg d) := if b then -X else X

def omission (W : ChartTable d) (p : ℕ → Address → Prop) (b : Bool) (t : ℝ) :=
  ∑ s ∈ W.radii, ∑ z ∈ W.sites.filter (fun z => ¬p s z), orientTerm b (W.entry s z t)

theorem omission_eq (W : ChartTable d) (p : ℕ → Address → Prop) (b : Bool) (t : ℝ) :
    (if b then driveSum (selectTerms W p) t - driveSum W t
      else driveSum W t - driveSum (selectTerms W p) t) = omission W p b t := by
  cases b <;>
    simp only [driveSum,selectTerms,omission,orientTerm,Bool.false_eq_true,ite_false,ite_true,
      ← Finset.sum_sub_distrib,Finset.sum_filter] <;>
    apply Finset.sum_congr rfl <;> intro s hs <;>
    apply Finset.sum_congr rfl <;> intro z hz <;>
    by_cases h : p s z <;> simp [h]

def relativeDrive (W : ChartTable d) (p : ℕ → Address → Prop) (b : Bool)
    (H J : ℝ → Alg d) (V : Alg d) : Drive d where
  radii := fun _ => W.radii
  sites := fun _ s => W.sites.filter fun z => ¬p s z
  priceAt := fun t s z => ‖orientTerm b (W.entry s z t)‖
  letter := fun t s z => similarity (leftFlow H t * V) (orientTerm b (W.entry s z t))
  path := leftFlow (similarity V ∘ relativeGen H J)

theorem relative_comparison (hw : Listed a h u k E W) (hv : Growth a P V)
    {b : Bool} {H J : ℝ → Alg d} (hh : Continuous H) (hj : Continuous J)
    (hd : ∀ t, J t - H t = omission W p b t)
    (ho : ∀ s ∈ W.radii, ∀ z ∈ W.sites, ¬p s z → dropped a h u k z.2 s z.1 w)
    (hg : ∀ t ∈ Set.Icc (0:ℝ) 1, Growth a (growthCost E) (leftFlow H t))
    (ha : 0 ≤ A) (hr : composeRate (growthCost E) P 14 ≤ A) (hb : E (ask A) ≤ B) :
    Comparison a h u k w A B (similarity V ((leftFlow H 1)⁻¹ * leftFlow J 1)) := by
  let D := relativeDrive W p b H J V
  have hc := (similarity V).continuous.comp (relative_cont hh hj)
  have he : similarity V ((leftFlow H 1)⁻¹ * leftFlow J 1) =
      leftFlow (similarity V ∘ relativeGen H J) 1 := by
    change similarity V (rel (leftFlow H 1) (leftFlow J 1)) = _
    rw [relative_flow hh hj,similar_flow (relative_cont hh hj) hv.unit]
  rw [he]
  refine ⟨D,drive_flow hc rfl ?_ ?_ ?_,?_⟩
  · intro t _
    simp only [D,relativeDrive,pathH,Function.comp_apply,relativeGen,hd,
      ← similarity_pair (left_unit hh t) hv.unit,omission,map_sum]
  · intro t _ s hs z hz
    exact ho s hs z (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2
  · intro t ht s hs z hz
    have h₁ := hw.price (ask A) (by unfold ask; linarith) s hs z (Finset.mem_filter.mp hz).1 t ht
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_right hb (exp_pos _).le)
    change ‖orientTerm b _‖ ≤ _
    cases b <;> simpa [orientTerm] using h₂
  · intro t ht s hs z hz
    have h₁ := hw.place s hs z (Finset.mem_filter.mp hz).1 t
    apply growth_weaken (growth_mul (hg t ht) hv) (by norm_num : (1:ℝ) ≤ 14) hr
      (radial h u k z.2 z.1) (transverse k z.2 z.1) s (orientTerm b (W.entry s z t))
    unfold orientTerm
    split
    · simpa using! supported_scale h₁ (-1)
    · exact h₁

def endFlow (W : ChartTable d) := leftFlow (driveSum W) 1

theorem end_growth (hw : Listed a h u k E W) :
    Growth a (growthCost E) (endFlow W) ∧ Growth a (growthCost E) (endFlow W)⁻¹ :=
  table_growth hw (Set.right_mem_Icc.mpr zero_le_one)

theorem drop_right (hw : Listed a h u k E W) (hv : Growth a P V)
    (ho : ∀ s ∈ W.radii, ∀ z ∈ W.sites, ¬p s z → dropped a h u k z.2 s z.1 w)
    (ha : 0 ≤ A) (hr : composeRate (growthCost E) P 14 ≤ A) (hb : E (ask A) ≤ B) :
    Comparison a h u k w A B (similarity V ((endFlow W)⁻¹ * endFlow (selectTerms W p))) :=
  relative_comparison hw hv (b := true) (drive_cont hw) (drive_cont (select_listed hw p))
    (fun t => omission_eq W p true t) ho (fun _ ht => (table_growth hw ht).1) ha hr hb

theorem drop_left (hw : Listed a h u k E W) (hv : Growth a P V)
    (ho : ∀ s ∈ W.radii, ∀ z ∈ W.sites, ¬p s z → dropped a h u k z.2 s z.1 w)
    (ha : 0 ≤ A) (hr : composeRate (growthCost E) P 14 ≤ A) (hb : E (ask A) ≤ B) :
    Comparison a h u k w A B (similarity V ((endFlow (selectTerms W p))⁻¹ * endFlow W)) :=
  relative_comparison hw hv (b := false) (drive_cont (select_listed hw p)) (drive_cont hw)
    (fun t => omission_eq W p false t) ho (fun _ ht => (table_growth (select_listed hw p) ht).1)
      ha hr hb

theorem identity_growth (a : Axes S) (d : Sites S) :
    Growth a (fun q => q) (1 : Alg d) := by
  refine ⟨isUnit_one,fun _ h => h,?_⟩
  intro q hq R D i X hx
  rw [similarity_apply,inv_one,one_mul,mul_one]
  exact (Expanded.single (s := envelope a R D) (q := q) i hx).relax
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (norm_nonneg _))

end TwoD.X
