import LaneX.Operate
import LaneX.Coordinates
import LaneX.Slots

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
set_option maxHeartbeats 280000
variable {Z Y : Finset (Torus L)} {P : Alg (doubled e)}

abbrev Archive (e : Sites (Torus L)) (Z Y : Finset (Torus L)) := Config e × Triple e Z Y

def files (e : Sites (Torus L)) (hd : Disjoint Z Y) : Archive e Z Y ≃ Config (doubled e) :=
  (Equiv.prodCongr (Equiv.refl _) (split3 e hd)).trans (splitCfg e true Finset.univ).symm

theorem files_face (hd : Disjoint Z Y) (x : Archive e Z Y) (i : Torus L) :
    (files e hd x (false,i) : Local e i) = decode3 x.2 i := by
  simp [files,splitCfg,route,split3]
  rfl

theorem files_back (hd : Disjoint Z Y) (x : Archive e Z Y) (i : Torus L) :
    (files e hd x (true,i) : Local e i) = x.1 i := by
  simp [files,splitCfg,route]
  rfl

theorem files_vis (hd : Disjoint Z Y) (U : Alg e) :
    inBasis (files e hd) (vis e U) = (1 : Alg e) ⊗ₖ encodeOp hd U := by
  ext x y
  change drawn e true ∅ U (files e hd x) (files e hd y) = _
  have he : (∀ i, files e hd x (!(route true ∅ i).1,i) =
      files e hd y (!(route true ∅ i).1,i)) ↔ x.1 = y.1 := by
    rw [funext_iff]
    apply forall_congr'
    intro i
    change (files e hd x (true,i) = files e hd y (true,i)) ↔ _
    exact (congrArg₂ Eq (files_back hd x i) (files_back hd y i)).to_iff
  rw [drawn,of_apply,kroneckerMap_apply,Matrix.one_apply,encode_entry]
  simp only [he]
  split
  · rw [one_mul]
    have hx (x : Archive e Z Y) :
        (fun i => files e hd x (route true ∅ i) : Config e) = decode3 x.2 := by
      funext i
      exact files_face hd x i
    rw [hx,hx]
  · rw [zero_mul]

theorem basis_target (hd : Disjoint Z Y) (V : Alg e) :
    inBasis (files e hd) (vis e V) = (1 : Alg e) ⊗ₖ (encodeOp hd V) := files_vis hd V

theorem basis_pair (q : κ ≃ ι) (X Y : Op ι) :
    trace (inBasis q X * inBasis q Y) = trace (X*Y) := by rw [← inBasis_mul,trace_basis]

def inverseDim (e : Sites (Torus L)) := (Fintype.card (Config e):ℝ)⁻¹

theorem dim_pos (e : Sites (Torus L)) : 0 < inverseDim e := by
  letI := config_ne e
  exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

theorem tr_first_id (V : Op κ) (ι : Type) [Fintype ι] [DecidableEq ι] :
    trFirst ((1 : Op ι) ⊗ₖ V) = (Fintype.card ι:ℝ) • V := by
  ext i j
  simp [trFirst]

theorem archive_face (hd : Disjoint Z Y) {A : Alg e}
    (hp : keep (doubled e) (face L) P = vis e A) :
    trFirst (inBasis (files e hd) (inverseDim e • P)) = encodeOp hd A := by
  have ht : trFirst (inBasis (files e hd) P) = trFirst (inBasis (files e hd) (vis e A)) := by
    apply by_traces
    intro U
    let V : Alg e := inBasis (split3 e hd).symm U
    have hv : encodeOp hd V = U := inBasis_back _ _
    rw [← trace_on_right,← trace_on_right,← hv,← files_vis,basis_pair,basis_pair,← hp,
      inside_pair (vis_sup V)]
  change trFirst (inverseDim e • inBasis (files e hd) P) = _
  have hn := inv_pos.mp (dim_pos e)
  rw [trFirst_smul,ht,files_vis,tr_first_id,inverseDim,inv_smul_smul₀ hn.ne']

end TwoD.X
