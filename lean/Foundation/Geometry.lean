import Foundation.Basis
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


/-- Clockwise representative, including the two possible cuts at the origin. -/
def forward {L : ℕ} (x y : Fin L) : ℕ :=
  if x.val ≤ y.val then y.val - x.val else L - (x.val - y.val)

theorem forward_dist {L : ℕ} (x y : Fin L) :
    forward x y < L ∧ cycleDist x y = min (forward x y) (L-forward x y) := by
  simp only [forward, cycleDist]
  split <;> omega

theorem forward_inj {L : ℕ} (x : Fin L) : Function.Injective (forward x) := by
  intro a b he
  apply Fin.ext
  unfold forward at he
  split at he <;> split at he <;> omega

/-- Encode both arcs without double-counting the centre. Works also when they overlap. -/
def arc {L : ℕ} (r : ℕ) (x y : Fin L) :=
  if forward x y ≤ r then forward x y else r + (L - forward x y)

theorem arc_le {L r : ℕ} (x y : Fin L) (h : cycleDist x y ≤ r) : arc r x y < 2*r+1 := by
  have := forward_dist x y
  unfold arc
  split <;> omega

theorem arc_inj {L : ℕ} (r : ℕ) (x : Fin L) : Function.Injective (arc r x) := by
  intro a b he
  apply forward_inj x
  have ha := forward_dist x a
  have hb := forward_dist x b
  unfold arc at he
  split at he <;> split at he <;> omega

/-- Diameter implies a uniform support bound in every fixed dimension. -/
theorem box_card {L D r : ℕ} (u : S → Fin D → Fin L) (hu : Function.Injective u)
    (t : Finset S) (ht : ∀ x ∈ t, ∀ y ∈ t, ∀ i, cycleDist (u x i) (u y i) ≤ r) :
    t.card ≤ (2*r+1)^D := by
  rcases t.eq_empty_or_nonempty with he|⟨x,hx⟩
  · simp [he]
  let f : t → Fin D → Fin (2*r+1) :=
    fun y i => ⟨arc r (u x i) (u y.val i), arc_le _ _ (ht x hx y.val y.property i)⟩
  have hi : Function.Injective f := by
    intro y z e
    apply Subtype.ext
    apply hu
    funext i
    exact arc_inj r (u x i) (congrArg Fin.val (congrFun e i))
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f hi

def boxBounds (D d₀ : ℕ) (r J : ℝ) (z : ℕ) (β : ℝ) : Bounds :=
  ⟨d₀, (2*⌈r⌉₊+1)^D, max z 1, max (β*J) 1, by exact Nat.succ_le_of_lt (by positivity),
    le_max_right .., le_max_right ..⟩

theorem box_bounded {L D d₀ z : ℕ} {β r J : ℝ} (hβ : 0 < β)
    (u : S → Fin D → Fin L) (hu : Function.Injective u) (h : Interaction d)
    (hx : ∀ x, d.dim x ≤ d₀ ∧ incidence h x ≤ z)
    (hi : ∀ i, ‖h.term i‖ ≤ J ∧ ∀ x ∈ h.supp i, ∀ y ∈ h.supp i,
      ∀ k, (cycleDist (u x k) (u y k) : ℝ) ≤ r) :
    Bounded (boxBounds D d₀ r J z β) β h := by
  refine ⟨fun x => ⟨(hx x).1, (hx x).2.trans (le_max_left ..)⟩, fun i => ⟨?_, ?_⟩⟩
  · refine box_card u hu _ ?_
    intro x hxt y hyt k
    exact_mod_cast ((hi i).2 x hxt y hyt k).trans (Nat.le_ceil r)
  · rw [norm_smul, Real.norm_of_nonneg hβ.le]
    exact (mul_le_mul_of_nonneg_left (hi i).1 hβ.le).trans (le_max_left ..)

theorem sheet_bounded {L d₀ z : ℕ} {β r J : ℝ} (hβ : 0 < β)
    {e : Sites (Torus L)} {h : Interaction e} (hh : Sheet d₀ r J z h) :
    Bounded (boxBounds 2 d₀ r J z β) β h := by
  let u : Torus L → Fin 2 → Fin L := fun x => ![x.1, x.2]
  have hu : Function.Injective u := fun _ _ he =>
    Prod.ext (congrFun he 0) (congrFun he 1)
  refine box_bounded hβ u hu h hh.1 fun i => ⟨(hh.2 i).1, ?_⟩
  intro x hx y hy k
  apply le_trans _ ((hh.2 i).2 x hx y hy)
  apply Nat.cast_le.mpr
  fin_cases k
  · exact le_max_left ..
  · exact le_max_right ..

end TwoD
