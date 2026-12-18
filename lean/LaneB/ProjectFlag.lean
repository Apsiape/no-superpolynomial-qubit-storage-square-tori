import LaneB.BlockSource
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}

def singleSector (b : Bool) (s t : Finset (Torus L)) (z : ℝ) (A : Alg e)
    (U : Alg (doubled e)) := slack z (averageOut (chosen b s t)ᶜ (padded b s A))
      (averageOut (chosen b s t)ᶜ U)

def finalSector (s : Finset (Torus L)) (z : ℝ) (A : Alg e)
    (U : Alg (doubled e)) := remainder z (averageOut (chosen false s sᶜ)ᶜ (padded false s A))
      (averageOut (chosen false s sᶜ)ᶜ U)

theorem single_sector {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1/8)
    {b : Bool} {s t : Finset (Torus L)} {A : Alg e} {U : Alg (doubled e)}
    {v : Finset (Slots L)} (ha : A.PosSemidef)
    (hs : Supported (doubled e) v (padded b s A))
    (hu : U.PosSemidef) (hv : Supported (doubled e) v U)
    (h : ∀ T : Alg e, Supported e t T → boundedRel z (quad U (drawn e b s T)) (quad A T)) :
    let V := singleSector b s t z A U
    V.PosSemidef ∧ Supported (doubled e) v V := by
  have h1 := drawn_close ha.isHermitian hu.isHermitian h
  have h2 := (avg_positive (chosen b s t)ᶜ (padded_positive ha b s).nonneg).posSemidef
  exact ⟨(flag_sectors z hz hz' _ _ h2 h1).1,
    supported_sub (supported_scale (shadow_support hs _) _) (supported_scale (shadow_support hv _) _)⟩

theorem single_test {b : Bool} {s t : Finset (Torus L)} {A T : Alg e}
    {U : Alg (doubled e)} {z : ℝ} (ht : Supported e t T) :
    quad (singleSector b s t z A U) (drawn e b s T) =
    (1-4*z)*quad A T - flagQ z*quad U (drawn e b s T) := by
  have h := drawn_support ht b s
  rw [singleSector,slack,quad_sub,quad_scale,quad_scale,shadow_quad _ h,shadow_quad _ h,quad_padded]

theorem final_sector {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1/8)
    {s : Finset (Torus L)} {A : Alg e} {U : Alg (doubled e)}
    {v : Finset (Slots L)} (ha : A.PosSemidef)
    (hs : Supported (doubled e) v (padded false s A))
    (hu : U.PosSemidef) (hv : Supported (doubled e) v U)
    (h : ∀ T : Alg e, Supported e sᶜ T → boundedRel z (quad U (drawn e false s T)) (quad A T)) :
    let V := finalSector s z A U
    V.PosSemidef ∧ Supported (doubled e) v V := by
  have h1 := drawn_close ha.isHermitian hu.isHermitian h
  have h2 := (avg_positive (chosen false s sᶜ)ᶜ (padded_positive ha false s).nonneg).posSemidef
  refine ⟨(flag_sectors z hz hz' _ _ h2 h1).2.1,?_⟩
  unfold finalSector remainder
  have hk := shadow_support hs (chosen false s sᶜ)ᶜ
  rw [← sub_neg_eq_add]
  apply supported_sub (supported_sub hk (supported_scale hk _))
  rw [← neg_smul]
  exact supported_scale (shadow_support hv _) _

theorem final_test {b : Bool} {s : Finset (Torus L)} {A T : Alg e}
    {U : Alg (doubled e)} {z : ℝ} (ht : Supported e sᶜ T) :
    quad (finalSector s z A U) (drawn e b s T) =
    (1-2*(1-4*z))*quad A T + flagQ z*quad U (drawn e false s T) := by
  have h := drawn_support ht false s
  have he : drawn e b s T = drawn e false s T := (drawn_fixed ht b).trans (drawn_fixed ht false).symm
  rw [he,finalSector,remainder,quad_add,quad_sub,quad_scale,quad_scale,shadow_quad _ h,shadow_quad _ h,quad_padded]
  ring


end TwoD.B
