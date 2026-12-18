import LaneB.PhysicalFree
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {L h r k : ℕ} {e : Sites (Torus L)} {Z : Finset (Torus L)}
  {v : TwoD.J.Visible} {a : Axes (Torus L)} {m : BandModel e Z v}
  {H : ℝ} {o : Torus L}

def paddedRight (m : BandModel e Z v) := surround (Fin v.j) (bandW m)

def paddedTrace (m : BandModel e Z v) := liftR (Fin v.y) (external (Fin v.j) (bandY m))

def paddedLeft (m : BandModel e Z v) := liftR (Fin v.y) (bandP m)

theorem padded_left (hf : BandForm a o h r k H m) :
    zGram (paddedLeft m) = fullWeight m (Dl m) := by
  apply full_fit
  rw [paddedLeft,bandP,fit_gram,fit_front,← thicken_front,← thicken_gram,
    ← (ends_sqrt hf).1,zGram,sqrt_gram _ hf.left.1.posSemidef.nonneg]

theorem padded_right (hf : BandForm a o h r k H m) :
    zGram (paddedRight m) = fullWeight m (Dr m) := by
  apply full_fit
  rw [paddedRight,bandW,fit_gram,fit_back,← thicken_back,← thicken_gram,
    ← (ends_sqrt hf).2.1,zGram,sqrt_gram _ hf.right.1.posSemidef.nonneg]

theorem full_fill (m : BandModel e Z v) (D : VisibleOp v) :
    liftR (Fin v.y) (trOut (fullWeight m D)) = fullWeight m (fillExit v D) := by
  apply full_fit
  have hw : fitMatrix (Equiv.refl _) (wholeSpace m) (Equiv.refl _) (fullWeight m D) =
      thicken (Piece e Zᶜ) D :=
    fit_inverse (Equiv.refl _) (wholeSpace m).symm (Equiv.refl _) _
  ext ⟨⟨i,⟨x,u⟩⟩,b⟩ ⟨⟨j,⟨y,z⟩⟩,c⟩
  have he (a : Fin v.y) :
      fullWeight m D ((i,wholeSpace m (x,u)),a) ((j,wholeSpace m (y,z)),a) =
      D ((i,x),a) ((j,y),a) * (1 : Op (Piece e Zᶜ)) u z :=
    congrArg (fun A => A ((i,(x,u)),a) ((j,(y,z)),a)) hw
  change (∑ a,fullWeight m D ((i,wholeSpace m (x,u)),a) ((j,wholeSpace m (y,z)),a)) *
      (1 : Op (Fin v.y)) b c =
    (∑ a,D ((i,x),a) ((j,y),a)) * (1 : Op (Fin v.y)) b c * (1 : Op (Piece e Zᶜ)) u z
  simp_rw [he]
  rw [← Finset.sum_mul,mul_right_comm]

theorem padded_trace (hf : BandForm a o h r k H m) :
    zGram (paddedTrace m) = fullWeight m (fillExit v (Dr m)) := by
  rw [← full_fill,← padded_right hf,paddedRight,zGram,zGram,← surround_adj,← surround_mul,surround_out,
    trace_root_eq,external_mul,external_adj,lift_mul,lift_adj]
  rfl

theorem left_gram_mul {A B : Op ι} (hc : Commute A B) (hb : B.IsHermitian) :
    zGram (A*B) = zGram B * zGram A := by
  rw [zGram,zGram,zGram,conjTranspose_mul,hb.eq,← mul_assoc,← mul_assoc,hc.eq,
    mul_assoc B A B,hc.eq,← mul_assoc]

theorem padded_joint (hf : BandForm a o h r k H m) :
    zGram (paddedRight m*paddedLeft m) = fullWeight m (Dl m*Dr m) ∧
    zGram (paddedTrace m*paddedLeft m) = fullWeight m (Dl m*fillExit v (Dr m)) := by
  have hp : (paddedLeft m).IsHermitian := lift_herm (band_pd hf).1.isHermitian
  have ht : Commute (paddedTrace m) (paddedLeft m) := by
    unfold paddedLeft paddedTrace
    show _ * _ = _ * _
    rw [← lift_mul,← lift_mul,(band_commutes hf).2.eq]
  have hu : Commute (paddedRight m) (paddedLeft m) := (band_commutes hf).1
  constructor
  · rw [left_gram_mul hu hp,padded_left hf,padded_right hf,full_weight_mul]
  · rw [left_gram_mul ht hp,padded_left hf,padded_trace hf,full_weight_mul]


end TwoD.B
