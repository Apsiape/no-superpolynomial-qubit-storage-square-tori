import LaneB.Separate
import LaneB.BandRoots
import LaneB.TraceRoot
import LaneB.ExtendEnds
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

def bandP (m : BandModel e Z v) := moveFront (wholeSpace m) (frontMore (Piece e Zᶜ) (fromLeft m))

def bandW (m : BandModel e Z v) := moveBack (wholeSpace m) (backMore (Piece e Zᶜ) (fromRight m))

def bandY (m : BandModel e Z v) := traceRoot (bandW m)

def sheetGram (m : BandModel e Z v) :=
  zGram (liftR (Fin v.y) (external (Fin v.j) (boltz (1/2) (energy m.interaction))) *
    (surround (Fin v.j) (bandW m)*liftR (Fin v.y) (bandP m)))

theorem band_pd (hf : BandForm a o h r k H m) :
    (bandP m).PosDef ∧ (bandW m).PosDef ∧ (bandY m).PosDef := by
  obtain ⟨hl,hr,ht⟩ := ends_pd hf
  have hp : (bandP m).PosDef := by
    unfold bandP moveFront frontMore fromLeft
    exact ((pair_pd _ (sqrt_pd_of_pd hl)).submatrix (Equiv.injective _)).submatrix
      (Equiv.injective _)
  have hw : (bandW m).PosDef := by
    unfold bandW moveBack backMore fromRight
    exact ((pair_pd _ (sqrt_pd_of_pd hr)).submatrix (Equiv.injective _)).submatrix
      (Equiv.injective _)
  let _ : Nonempty (Fin v.y) := ⟨⟨0,hf.inhabited.2.2⟩⟩
  exact ⟨hp,hw,trace_root_pd hw⟩

theorem band_commutes (hf : BandForm a o h r k H m) :
    Commute (surround (Fin v.j) (bandW m)) (liftR (Fin v.y) (bandP m)) ∧
    Commute (external (Fin v.j) (bandY m)) (bandP m) := by
  suffices hc : Commute (surround (Fin v.j) (bandW m)) (liftR (Fin v.y) (bandP m)) from
    ⟨hc,trace_root_comm (band_pd hf).2.1 hc⟩
  have he := congrArg (thicken (Piece e Zᶜ)) (ends_compatible hf).1.eq
  rw [thicken_mul,thicken_mul,thicken_front,thicken_back] at he
  let u := wholeSpace m
  let t := Equiv.refl (Fin v.j)
  let w := Equiv.refl (Fin v.y)
  have hi : Function.Injective (fitMatrix t u w) :=
    Function.LeftInverse.injective (fit_inverse t u w)
  apply hi
  dsimp only [t,w,u,bandP,bandW]
  rw [fit_mul,fit_mul,fit_front,fit_back]
  exact he

theorem ends_padded_gram (hf : BandForm a o h r k H m) :
    thicken (Piece e Zᶜ) v.split = fitMatrix (Equiv.refl _) (wholeSpace m) (Equiv.refl _) (sheetGram m) := by
  rw [ends_gram hf,sheetGram,bandW,bandP,thicken_gram,fit_gram,thicken_mul,thicken_mul,
    fit_mul,fit_mul,fit_leg,whole_boltz hf,fit_front,fit_back,thicken_front,thicken_front,
    thicken_back,front_external]

theorem band_correct (hf : BandForm a o h r k H m) {δ : ℝ}
    (hc : ∃ R : Channel (Config e) (Config e × Fin v.y),
      Close δ (marginalRecover R (sheetGram m)) (sheetGram m)) :
    TwoD.J.Correct v δ := by
  let _ : Nonempty (Piece e Zᶜ) := ⟨fun x => ⟨0,e.pos x.val⟩⟩
  exact correct_of_padding v (wholeSpace m) (ends_padded_gram hf) hc


end TwoD.B
