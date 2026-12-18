import LaneD.NamedCoast
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

variable {τ : Type} [Fintype τ] [DecidableEq τ]
variable {L h k n m d₀ z : ℕ} {e : Sites (Torus L)} {s : Finset (Torus L)}
  {r J β : ℝ} {F : Interaction e}
variable {b : CoastParams} {p : Coast s b.span ⌈b.range⌉₊ h k}
  {q : Config e ≃ (ι × κ)} {P Y : Op ι} {W : Op (ι × κ)}

theorem recover_exterior [Nonempty κ] {q : Config e ≃ (ι × κ)} (hq : Factors p.right.insideᶜ q)
    {c : ℝ} (u : RimBudget b c k) (hf : b.valid F) (v : CoastRestore b F p)
    {Z : Op (Config e × τ)} (hz : Outside (d := e) p.left.inside Z)
    (ht : IsState (amp Z (liftR τ (zGram (rotate v.full (boltz (1/2) (energy F))))))) :
    ∃ E : Channel (Config e) (Config e), Confined (ballOn s (5*h)) E ∧
      Uses (ballOn s h)ᶜ E ∧ Fixes (4*b.price c k)
        (amp Z (liftR τ (zGram (rotate v.full (boltz (1/2) (energy F)))))) E := by
  obtain ⟨H,A,P,W,hH,hH',hA,g,hcl⟩ := ends_exist hf hq v
  obtain ⟨C,hg,hr,hl⟩ := recover_inside g hq u hH hH' hA
  let D := zGram (rotate v.full (boltz (1/2) (energy F)))
  let a := b.gramFee c k
  have ha := b.gram_nn u.pos k
  have hb := mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (b.band_nn u.pos k)
  have hd : 0 ≤ D := (Matrix.posSemidef_self_mul_conjTranspose _).nonneg
  have hp : 0 ≤ rimState A P W := (Matrix.posSemidef_self_mul_conjTranspose _).nonneg
  have hp' : 0 ≤ inBasis q (rimState A P W) := inBasis_le q hp
  obtain ⟨h₁,h₂⟩ := norm_order hp' hcl (b.err_nn _) u.near
  let V := inFamily q (reduced a C)
  have hlow : CoversMass (2*b.price c k) D (pushState V D) :=
    CoversMass.weaken hd (reduced_floor ha hb (mul_nonneg (by norm_num) (b.err_nn _))
      hd hp hr h₁ h₂) (coast_charge u).1
  have hi (X) : Supported e (ballOn s h)ᶜ (pull V X) := by
    obtain ⟨Y,hY⟩ := reduced_avoids q ha C X
    rw [show pull V X = _ from hY]
    exact supported_mono p.gaps.inside_out (hq.supp _)
  obtain ⟨E,he,he',he''⟩ := complete_recovery (κ := τ) (reduced_basis q ha hg).1 hl hi
  have hout : p.left.inside ⊆ ballOn s (5*h) := ball_mono _ (by have := p.high; omega)
  refine ⟨E,fun t h => he t (hout.trans h),he',?_⟩
  have hl' := (hlow.tensor (κ := τ)).pullback Z
  have he₀ := he'' _ ht.1.nonneg
  rw [amplify_exterior hz hl] at he₀
  have hfin : CoversMass (2*b.price c k) (amp Z (liftR τ D)) (amplify E.act (amp Z (liftR τ D))) :=
    le_trans hl' he₀
  have hz' := (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (b.err_nn k)).trans (coast_charge u).2
  exact within_mono (hfin.within ht (wide_state E ht) (by positivity)) (by linarith)

end TwoD.D
