import LaneB.BandRead
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}

variable {Z : Finset (Torus L)} {v : TwoD.J.Visible}

theorem box_join {A X Y : Op ι} {b : ℝ} (hb : 0 ≤ b)
    (hx : orderBox A b (amp X A)) (hy : orderBox A b (amp Y A)) :
    orderBox A (b*b) (amp (X*Y) A) := by
  rw [amp_mul]
  have h := amp_mono X hy.1
  have g := amp_mono X hy.2
  change amp X A ≤ amp X (b • amp Y A) at h
  change amp X (amp Y A) ≤ amp X (b • A) at g
  rw [amp_scalar] at h g
  unfold orderBox
  rw [← smul_smul,← smul_smul]
  exact ⟨hx.1.trans (smul_le_smul_of_nonneg_left h hb),
    g.trans (smul_le_smul_of_nonneg_left hx.2 hb)⟩

theorem box_amp {A X Y : Op ι} {b : ℝ} (hb : 0 < b) (ha : 0 ≤ A)
    (h : orderBox A b Y) (hx : Commute X Y) (hx' : Commute Xᴴ Y) :
    amp X A ≤ (b*‖X‖)^2 • A := by
  have hy : 0 ≤ Y := by
    simpa only [smul_smul,inv_mul_cancel₀ hb.ne',one_smul] using smul_nonneg (inv_pos.mpr hb).le (ha.trans h.1)
  have he := amp_mono X h.1
  change amp X A ≤ amp X (b • Y) at he
  rw [amp_scalar] at he
  refine he.trans ((smul_le_smul_of_nonneg_left
    ((central_amp_bound hy hx hx').trans (smul_le_smul_of_nonneg_left h.2 (sq_nonneg _))) hb.le).trans_eq ?_)
  rw [smul_smul,smul_smul]
  congr 1
  ring

theorem band_mask (s : Finset (Torus L)) (i j : Config e) :
    Supported e s (mask s i j) :=
  mask_support fun _ _ => mask_commute disjoint_compl_right _ _ _ _

theorem band_comm {s t : Finset (Torus L)} (m : BandModel e Z v) (hs : s ⊆ Z) (ht : t ⊆ Z)
    (hst : Disjoint s t) {Y : VisibleOp v}
    (hu : ∀ U : Alg e, U ∈ unitary (Alg e) → Supported e s U → Commute (bandLift m U) Y)
    (hv : ∀ U : Alg e, U ∈ unitary (Alg e) → Supported e t U → Commute (bandLift m U) Y)
    {A : Alg e} (ha : Supported e (s ∪ t) A) : Commute (bandLift m A) Y := by
  have h (i j : Config e) : Commute (bandLift m (mask (s ∪ t) i j)) Y := by
    rw [← mask_union hst,bandLift_mul m (supported_mono hs (band_mask _ _ _))
      (supported_mono ht (band_mask _ _ _))]
    exact (commute_region hu (band_mask s i j)).mul_left (commute_region hv (band_mask t i j))
  obtain ⟨A,rfl⟩ := ha
  rw [embed_expand]
  show _ * _ = _ * _
  simp only [map_sum,map_smul,Matrix.sum_mul,Matrix.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    ((h _ _).smul_left _).eq


end TwoD.B
