import LaneX.Coordinates
import LaneX.Bounds

noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.X
open TwoD.B
open TwoD.J (Mesh Slots doubled drawn route layers original)

set_option linter.unusedSectionVars false

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {F : Interaction e}
variable {d₀ z m : ℕ} {r J β C c A B H Q q : ℝ} {t : PerRates}

set_option maxHeartbeats 480000


open TwoD.J (JointSpace rotation)
set_option maxHeartbeats 540000
variable {Z Y : Finset S} {X U : Op ι}

theorem basis_inj (q : κ ≃ ι) : Function.Injective (inBasis q) := by
  intro X Y h
  apply_fun inBasis q.symm at h
  have he (U : Op ι) : inBasis q.symm (inBasis q U) = U := inBasis_back q.symm U
  rwa [he,he] at h

theorem basis_amp (q : κ ≃ ι) (X U : Op ι) :
    inBasis q (amp X U) = amp (inBasis q X) (inBasis q U) := by
  rw [amp,amp,inBasis_mul,inBasis_mul,inBasis_adj]

theorem basis_rot (q : κ ≃ ι) : rotation (inBasis q X) ↔ rotation X := by
  rw [rotation,← inBasis_adj,← inBasis_mul,← inBasis_mul,← inBasis_one q,
    (basis_inj q).eq_iff,(basis_inj q).eq_iff]
  rfl

theorem basis_band (q : κ ≃ ι) (h : OrderBand A B X U) :
    OrderBand A B (inBasis q X) (inBasis q U) :=
  ⟨inBasis_le q h.1,inBasis_le q h.2⟩

theorem basis_window (q : κ ≃ ι) (h : Window A X U) :
    Window A (inBasis q X) (inBasis q U) := basis_band q h

def basisLin (q : κ ≃ ι) : Op ι →L[ℝ] Op κ :=
  LinearMap.toContinuousLinearMap {
    toFun := inBasis q
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

theorem basis_exp (q : κ ≃ ι) (A : Op ι) : inBasis q (NormedSpace.exp A) =
    NormedSpace.exp (inBasis q A) := by
  have h := exp_map_series (basisLin q) A
  have e (n : ℕ) : inBasis q (A^n) = (inBasis q A)^n := by
    induction n with
    | zero => rw [pow_zero,pow_zero,inBasis_one]
    | succ n ih => rw [pow_succ,inBasis_mul,ih,pow_succ]
  change HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • inBasis q (A^n))
    (inBasis q (NormedSpace.exp A)) at h
  simp_rw [e] at h
  exact h.unique (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) _)

theorem basis_boltz (q : κ ≃ ι) (X : Op ι) (r : ℝ) :
    inBasis q (boltz r X) = boltz r (inBasis q X) := by
  rw [boltz,basis_exp,boltz]
  rfl

theorem middle_rot (hd : Disjoint Z Y) {X : Op (Label d Z)} (hx : rotation X) :
    rotation (embed d Z (Matrix.reindex (partLabel d Z) (partLabel d Z) X)) := by
  rw [← basis_rot (split3 d hd)]
  change rotation (encodeOp hd _)
  rw [encode_middle]
  have h : X ∈ unitary (Op (Label d Z)) := ⟨hx.2,hx.1⟩
  have ht := lift_unitary (κ := Label d Y) (external_unitary (τ := Label d (Z ∪ Y)ᶜ) h)
  exact ⟨ht.2,ht.1⟩

theorem middle_boltz (hd : Disjoint Z Y) {K : Alg d} (hk : Supported d Z K) (r : ℝ) :
    encodeOp hd (boltz r K) = ((1 : Op (Label d (Z ∪ Y)ᶜ)) ⊗ₖ boltz r (middleOp Z K)) ⊗ₖ
      (1 : Op (Label d Y)) := by
  change inBasis (split3 d hd) (boltz r K) =
    liftR (Label d Y) (external (Label d (Z ∪ Y)ᶜ) (boltz r (middleOp Z K)))
  rw [basis_boltz,external_boltz,lift_boltz]
  have ht := encode_middle hd (middleOp Z K)
  rw [middle_read hk] at ht
  exact congrArg (boltz r) ht

end TwoD.X
