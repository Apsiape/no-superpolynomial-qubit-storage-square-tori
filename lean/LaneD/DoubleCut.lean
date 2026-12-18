import LaneD.Front
import LaneD.OnePatch
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {b : Bounds} {β : ℝ} {h : Interaction d} {I : Finset (Fin h.count)}

variable {a c : Fin h.count → Bool} {F : Tests d} {z : ℂ} {Q : Op (Config d × κ)} {M s : ℝ}

def allIn (h : Interaction d) : Fin h.count → Bool := fun _ => true

theorem allIn_base (h : Interaction d) (β : ℝ) : cutBase β h (allIn h) = β • energy h := by
  rw [cut_packet,← packet_one β h]
  rfl

theorem cut_second (hc : CutSet h I a c) : CutSet h I c (allIn h) :=
  fun i hi => ⟨(hc i hi).2,rfl⟩

def pairU (β : ℝ) (h : Interaction d) (a c : Fin h.count → Bool) :=
  cutU β h c (allIn h) * cutU β h a c

def pairF (β : ℝ) (h : Interaction d) (a c : Fin h.count → Bool) :=
  cutF β h a c * cutF β h c (allIn h)

def pairR (β : ℝ) (h : Interaction d) (a c : Fin h.count → Bool) :=
  (cutF β h c (allIn h))⁻¹ * (cutF β h a c)⁻¹

def pairWall (b : Bounds) (s : ℝ) (n : ℕ) :=
  wall s (cutMass b n) * wall s (cutMass b n)

theorem pairWall_pos (b : Bounds) (s : ℝ) (n : ℕ) : 0 < pairWall b s n :=
  mul_pos (wall_pos _ _) (wall_pos _ _)

def pairPrice (b : Bounds) (s : ℝ) (n : ℕ) :=
  (1+wall s (cutMass b n)) * gatePrice b s n

theorem pairPrice_nn (b : Bounds) (s : ℝ) (n : ℕ) : 0 ≤ pairPrice b s n :=
  mul_nonneg (add_nonneg zero_le_one (wall_pos _ _).le) (gatePrice_nn _ _ _)

theorem pair_restore (hb : Bounded b β h) (hc : CutSet h I a c) (hs : 0 ≤ s) (hs' : s ≤ s₀ b) :
    RestoreData (β • energy h) (cutBase β h a) (β • energy h) (pairU β h a c) (pairF β h a c)
      (pairR β h a c) s (pairWall b s I.card) := by
  have h' := restore_join (restoration hb hc hs hs') (restoration hb (cut_second hc) hs hs')
  rw [allIn_base] at h'
  exact h'

theorem pair_tracked (hb : Bounded b β h) (hβ : 0 < β) (hz : z.re = s)
    (hs : 0 ≤ s) (hs' : s ≤ s₀ b) (hm : 0 ≤ M)
    (he : UniformTrack z β (energy h) Q F M) (hc : CutSet h I a c) :
    Tracked z (β • energy h) Q (pairU β h a c) (pairPrice b s I.card * M) := by
  let _ := config_ne d
  have h1 := restoration hb hc hs hs'
  have h2 := restoration hb (cut_second hc) hs hs'
  have hk := scaled_herm (energy_hermitian h) β
  have h3 := track_unit (wall_pos s (cutMass b I.card)) (unitary_bound h2.unit)
    ((move_cost hk hz _).le.trans h1.left) (cut_track hb hβ hz hs hs' hm he (cut_second hc))
    (cut_track hb hβ hz hs hs' hm he hc)
  exact track_mono h3 (by unfold pairPrice;exact le_of_eq (by ring))

theorem up_adj (X : Op ι) : up κ Xᴴ = (up κ X)ᴴ := by rw [up,up,lift_adj,lift_adj]

theorem up_mul (X Y : Op ι) : up κ (X*Y) = up κ X * up κ Y := by
  rw [up,up,up,lift_mul,lift_mul]

theorem up_one : up κ (1:Op ι) = 1 := by rw [up,B.lift_one,B.lift_one]

theorem up_norm (X : Op ι) : ‖up κ X‖ ≤ ‖X‖ := (lift_norm _).trans (lift_norm _)

theorem up_unit {U : Op ι} (hu : U ∈ unitary (Op ι)) : up κ U ∈ unitary _ :=
  lift_unitary (lift_unitary hu)

theorem duplicate_pd {ρ : Op ι} {σ : Op κ} (hp : ρ.PosDef) (hq : σ.PosDef) :
    (ρ ⊗ₖ σ).PosDef := by
  have h := combined_herm (log_herm ρ) (log_herm σ)
  have he : ρ ⊗ₖ σ = boltz (-1) (combined (CFC.log ρ) (CFC.log σ)) := by
    rw [combined_boltz,boltz,boltz,neg_neg,one_smul,one_smul,
      CFC.exp_log _ hp.isStrictlyPositive,CFC.exp_log _ hq.isStrictlyPositive]
  rw [he]
  exact boltz_pd h _

end TwoD.D
