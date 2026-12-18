import LaneX.Stored
import LaneX.Clip
import LaneX.Undo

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


open TwoD.J (quad)
variable {Z Y v : Finset (Torus L)} {P : Alg (doubled e)}

theorem beforeExit (hd : Disjoint Z Y) (T : Op (JZ e Z Y)) :
    ∃ V : Alg e, Supported e Yᶜ V ∧ encodeOp hd V = liftR (Label e Y) T := by
  let q (x : Piece e Yᶜ) := ((split3 e hd).symm (extendCfg Yᶜ x)).1
  have he (x : Triple e Z Y) : q (restrictCfg Yᶜ (decode3 x)) = x.1 := by
    apply (untilY hd _ x).mp
    change ∀ i ∉ Y, split3 e hd ((split3 e hd).symm (extendCfg Yᶜ
      (restrictCfg Yᶜ (decode3 x)))) i = decode3 x i
    rw [Equiv.apply_symm_apply]
    simpa only [Finset.mem_compl] using
      (restrict_eq Yᶜ _ _).mpr (restrict_extend Yᶜ (restrictCfg Yᶜ (decode3 x)))
  refine ⟨embed e Yᶜ (T.submatrix q q),⟨_,rfl⟩,?_⟩
  ext x y
  rw [encode_entry,embed_out,submatrix_apply,he,he,liftR,kroneckerMap_apply,Matrix.one_apply]
  simp only [Finset.mem_compl,not_not,atY_eq hd]
  split <;> simp

theorem transfer_fixed (hv : v ⊆ Y) {V : Alg e} (hs : Supported e Yᶜ V)
    (P : Alg (doubled e)) :
    trace (reroute true v P * vis e V) = trace (P * vis e V) := by
  have hd : Disjoint Yᶜ v := disjoint_compl_left.mono_right hv
  have he : reroute true v (vis e V) = vis e V :=
    reroute_fixed _ (inside_compl (disjoint_layers hd) (wire_layers hs ∅))
  rw [← reroute_trace true v (P * vis e V),reroute_mul,he]

theorem same_input (hd : Disjoint Z Y) (hv : v ⊆ Y) (P : Alg (doubled e)) :
    trOut (trFirst (inBasis (files e hd) (reroute true v P))) =
      trOut (trFirst (inBasis (files e hd) P)) := by
  apply by_traces
  intro T
  obtain ⟨V,hs,he⟩ := beforeExit hd T
  rw [← trace_on_left,← trace_on_left,← trace_on_right,← trace_on_right,
    ← he,← files_vis,basis_pair,basis_pair,transfer_fixed hv hs]

end TwoD.X
