import LaneD.DisjointProjection
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

variable {p : Panel d} {X : Op (Config d × κ)} {I : Type}

def peel (p : Panel d) (X : Op (Config d × κ)) :=
  liftR κ p.L⁻¹ * X * liftR κ p.R⁻¹

theorem outside_peel (hx : Intertwines p X) :
    Outside (d := d) p.patch (peel p X) := by
  obtain ⟨Y,hy,rfl⟩ := (panel_form p X).mp hx
  rw [peel,← mul_assoc (liftR κ p.L⁻¹),← mul_assoc (liftR κ p.L⁻¹),← lift_mul,
    inv_l p.left,B.lift_one,one_mul,mul_assoc,← lift_mul,inv_r p.right,B.lift_one,mul_one]
  exact hy

theorem undo_peel (p : Panel d) (X : Op (Config d × κ)) :
    liftR κ p.L * peel p X * liftR κ p.R = X := by
  rw [peel,← mul_assoc (liftR κ p.L),← mul_assoc (liftR κ p.L),← lift_mul,
    inv_r p.left,B.lift_one,one_mul,mul_assoc,← lift_mul,inv_l p.right,B.lift_one,mul_one]

theorem peel_outside {s : Finset S} (hh : Disjoint s p.region)
    (hx : Outside (d := d) s X) : Outside (d := d) s (peel p X) := by
  intro A ha
  exact ((lift_disjoint hh ha (supported_inverse p.left p.ls)).mul_right (hx A ha)).mul_right
    (lift_disjoint hh ha (supported_inverse p.right p.rs))

def stripPanels (f : I → Panel d) : List I → Op (Config d × κ) → Op (Config d × κ)
  | [], X => X
  | i::l, X => stripPanels f l (peel (f i) X)

variable {f : I → Panel d} {l : List I}

theorem strip_outside {s : Finset S} (hd : ∀ i ∈ l, Disjoint s (f i).region)
    (hx : Outside (d := d) s X) : Outside (d := d) s (stripPanels f l X) := by
  induction l generalizing X with
  | nil => exact hx
  | cons i l ih =>
    exact ih (fun j hj => hd j (List.mem_cons_of_mem _ hj))
      (peel_outside (hd _ List.mem_cons_self) hx)

theorem strip_all (hd : l.Pairwise (fun i j => Disjoint (f i).region (f j).region))
    (hx : ∀ i ∈ l, Intertwines (f i) X) :
    ∀ i ∈ l, Outside (d := d) (f i).patch (stripPanels f l X) := by
  induction l generalizing X with
  | nil => simp
  | cons i l ih =>
    rw [List.pairwise_cons] at hd
    rw [List.forall_mem_cons] at hx ⊢
    simp only [stripPanels]
    refine ⟨strip_outside (fun j hj => Disjoint.mono_left (f i).inside (hd.1 j hj))
        (outside_peel hx.1),?_⟩
    apply ih hd.2
    exact fun j hj => preserve_panel (hx.2 j hj) (hd.1 j hj).symm
      (supported_inverse (f i).left (f i).ls) (supported_inverse (f i).right (f i).rs)

def dressPanels (f : I → Panel d) : List I → Op (Config d × κ) → Op (Config d × κ)
  | [], X => X
  | i::l, X => liftR κ (f i).L * dressPanels f l X * liftR κ (f i).R

theorem restore_all (f : I → Panel d) (l : List I) (X : Op (Config d × κ)) :
    dressPanels f l (stripPanels f l X) = X := by
  induction l generalizing X with
  | nil => rfl
  | cons i l ih => rw [stripPanels,dressPanels,ih,undo_peel]

theorem simultaneous_panels [Fintype I] {δ : I → ℝ}
    (hd : ∀ i j, i ≠ j → Disjoint (f i).region (f j).region)
    (hx : hs X = 1) (hδ : ∑ i, δ i < 1)
    (h : ∀ i, ∃ Y, Intertwines (κ := κ) (f i) Y ∧ hs (X-Y) ≤ δ i) :
    ∃ Y, hs Y = 1 ∧ (∀ i, Intertwines (f i) Y) ∧ hs (X-Y) ≤ 2 * ∑ i, δ i := by
  have hc (i j : I) (y : HSVec (Config d × κ)) :
      (panelSpace κ (f i)).starProjection ((panelSpace κ (f j)).starProjection y) =
      (panelSpace κ (f j)).starProjection ((panelSpace κ (f i)).starProjection y) := by
    by_cases he : i = j
    · rw [he]
    exact projections_commute (hd i j he) _
  have ha (i : I) : ∃ y ∈ panelSpace κ (f i), ‖vecHS X-y‖ ≤ δ i := by
    obtain ⟨Y,hy,he⟩ := h i
    exact ⟨vecHS Y,hy,by rw [← map_sub,vecHS_norm];exact he⟩
  obtain ⟨y,hy,hmem,he⟩ := unit_intersection Finset.univ (fun i => panelSpace κ (f i))
    ((vecHS_norm X).trans hx) δ hδ hc ha
  refine ⟨unvec y,by rw [← vecHS_norm,vec_unvec];exact hy,fun i => hmem i (Finset.mem_univ _),?_⟩
  rw [← vecHS_norm,map_sub,vec_unvec]
  exact he

end TwoD.D
