import LaneD.BothColours
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

open TwoD.J
attribute [local irreducible] TwoD.J.members
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}
variable {δ : ℝ} {A : Table e n}

def unscaledRow (g : Mesh L n h) (f : TwoD.J.Frame e n) (hn : 100 ∣ n) (δ : ℝ)
    (A : Table e n) (b : Bool) (r : RecordVec n) :=
  ∑ t, (putDisplay g f hn δ A).state Finset.univ (pairIdx b r t)

theorem trace_padded (b : Bool) (s : Finset (Torus L)) (X T : Alg e) :
    trace (padded b s X * drawn e b s T) = trace (X*T) := by
  let _ := config_ne e
  have hp : (Fintype.card (Config e) : ℂ) ≠ 0 := by positivity
  rw [padded,smul_mul_assoc,← drawn_mul,trace_smul,drawn_trace,Complex.real_smul,
    Complex.ofReal_inv,Complex.ofReal_natCast]
  field_simp

theorem retained_trace (hr : Realized g f hn δ A) (b : Bool) (r : RecordVec n)
    {Z : Alg e} (hz : Supported e (retainedAll g b (patternAt hn Finset.univ r)) Z) :
    trace (unscaledRow g f hn δ A b r * drawn e b (moved g hn Finset.univ) Z) =
      trace ((law δ r • f.ω) * Z) := by
  obtain ⟨_,_,he⟩ := hr.exterior
  have hp : (unscaledRow g f hn δ A b r).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun _ _ =>
      (display_positive hr _ _).nonneg)
  have ht : (law δ r • f.ω).IsHermitian := by
    show (law δ r • f.ω)ᴴ = _
    rw [conjTranspose_smul,star_trivial,he.state.isHermitian.eq]
  rw [← trace_padded b (moved g hn Finset.univ) (law δ r • f.ω) Z]
  refine trace_drawn (u := Finset.univ) Finset.inter_subset_right hp.isHermitian ht
    (B.support_iff_miss.mpr (by simp))
    (B.support_iff_miss.mpr (by simp)) ?_ (drawn_support hz _ _)
  intro T hT
  rw [unscaledRow,quad_sum,quad_scale]
  exact retained_quad hr _ b r T hT

end TwoD.D
