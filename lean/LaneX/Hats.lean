import LaneX.BaseFilters
import LaneX.Zones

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

set_option maxHeartbeats 900000
variable {a : Axes S} {u k : ℕ} {E : ℝ → ℝ} {X Y : Alg d} {W : ChartTable d}
variable {b : Bool} {s : Finset S}

def hatKeep (k : ℕ) (b : Bool) (i : ℕ) (z : Address) := keepHat k z.2 i b z.1

def hatFlow (k : ℕ) (b : Bool) (W : ChartTable d) := endFlow (selectTerms W (hatKeep k b))

theorem within_select (hw : Listed a h u k E W) (hs : Within s W) (p : ℕ → Address → Prop) :
    Supported d s (endFlow (selectTerms W p)) := by
  refine left_supported (drive_cont (select_listed hw p)) (fun t => ?_) _
  refine supported_sum _ fun i hi => supported_sum _ fun z hz => ?_
  dsimp only [selectTerms]
  split
  · exact hs _ hi _ hz t
  · exact TwoD.B.sup_zero _ _

structure Hat (a : Axes S) (h u k : ℕ) (E : ℝ → ℝ) (b : Bool) (s : Finset S)
    (X Y : Alg d) : Prop where
  shown : ∃ W, Organized a h u k E (edgeTag h u k b) X W ∧ Within s W ∧ Y = hatFlow k b W

theorem hat_local (hy : Hat a h u k E b s X Y) :
    Supported d s Y ∧ Growth a (growthCost E) Y ∧ Growth a (growthCost E) Y⁻¹ := by
  obtain ⟨W,hw,hs,rfl⟩ := hy.shown
  exact ⟨within_select hw.list hs _,end_growth (select_listed hw.list _)⟩

theorem hat_paired (hy : Hat a h u k E b s X Y) (hl : Layout a h u k) :
    paired a h u k b Y := by
  obtain ⟨W,hw,_,rfl⟩ := hy.shown
  exact paired_select hw.list hl hw.tag

theorem hat_compare (hy : Hat a h u k E b s X Y) {P : ℝ → ℝ} {D : Alg d}
    (hd : Growth a P D) (ha : 0 ≤ A) (hr : composeRate (growthCost E) P 14 ≤ A)
    (hb : E (ask A) ≤ B) :
    Comparison a h u k (.hat b) A B (similarity D (Y⁻¹ * X)) := by
  obtain ⟨W,hw,_,rfl⟩ := hy.shown
  rw [← hw.eqn]
  exact drop_left hw.list hd (fun _ _ z hz hn => ⟨hw.tag z hz,hn⟩) ha hr hb

theorem hat_compare_first (hy : Hat a h u k E b s X Y) (ha : 0 ≤ A)
    (hr : composeRate (growthCost E) (fun q => q) 14 ≤ A) (hb : E (ask A) ≤ B) :
    Comparison a h u k (.hat b) A B (Y⁻¹ * X) := by
  simpa only [similarity_apply,inv_one,one_mul,mul_one] using
    hat_compare hy (identity_growth a d) ha hr hb

theorem zone_half_rev (F : Interaction e) (a : Axes (Torus L)) (u k : ℕ)
    (b : Bool) (s : Finset (Torus L)) :
    boltz (1/2) (insideH F s) = (zoneF F a u k b s)ᴴ * zoneG F a u k b s * (zoneU F a u k b s)ᴴ := by
  have ht := congrArg Matrix.conjTranspose (zone_half F a u k b s)
  rw [(boltz_herm (show (insideH F s).IsHermitian from part_herm F _) _).eq,conjTranspose_mul,conjTranspose_mul,
    show (zoneG F a u k b s)ᴴ = zoneG F a u k b s from (boltz_herm (part_herm F _) _).eq,
    ← mul_assoc] at ht
  exact ht

end TwoD.X
