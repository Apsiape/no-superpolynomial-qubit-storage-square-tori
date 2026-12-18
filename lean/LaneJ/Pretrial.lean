import LaneJ.SeriesPair
import LaneJ.LocalOrder
import LaneJ.TrialCuts

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {S : Type} [Fintype S] [DecidableEq S] {a : Axes S} {d : Sites S}
variable {h r k i s j : ℕ} {e : Track} {w : Removal} {X Y : Alg d}
variable {A B C M N t : ℝ} {D : Drive d}
open Real
set_option maxHeartbeats 1700000
variable {T : Trial d} {m : Auxiliary d} {F G₀ P Z : Alg d}


theorem chain_diff (hf : IsUnit F) (hv : rotation Y) :
    unitDiff F X Y * unitDiff F Y Z = unitDiff F X Z := by
  rw [unitDiff,unitDiff,unitDiff,similarity_product _ _ F hf,mul_assoc X,← mul_assoc Yᴴ,hv.2,one_mul]

theorem near_exact (_h₀ : SectorCuts G₀ T m) (hs : Lists a h r k T m) (he : r ≤ 60*h) :
    unitDiff F T.U m.V = F⁻¹*leftRel T*F := by
  rw [unitDiff,leftRel,hs.early he,hs.exactNear he,mul_one]

theorem clean_rel (hf : IsUnit F) : F⁻¹*leftRel T*F*(F⁻¹*trimmedF T h r) =
    localRel F T h r := by
  rw [localRel,mul_assoc,← mul_assoc F,inv_right hf,one_mul,mul_assoc]

theorem pretrial_first (hh : RangeOK h r k) (ha : 0 ≤ A) (hb : 1 ≤ B) (hf : IsUnit F)
    (hc : SectorCuts G₀ T m) (hs : Lists a h r k T m) (he : Equations a h r k A B F T m)
    (hr : r ≤ 60*h) : twice a r k (2*growth (rateCost A B)) (localRel F T h r) := by
  rw [← clean_rel hf,← near_exact hc hs hr,trimmedF,ite_eq_left hr,two_mul]
  exact twice_mul (charge_pair hh ha hb he.trunc) (charge_pair hh ha hb he.clean)

theorem rapid_multiply {x y z : ℝ}
    (hx : Expanded d (fourBalls a r) 12 (X-1) x)
    (hy : Expanded d (fourBalls a r) 12 (Y-1) y) (hb : x*(y+1)+y ≤ z) :
    Expanded d (fourBalls a r) 12 (X*Y-1) z := by
  have hm := Expanded.add hy (expanded_one d (fourBalls a r) 12)
  rw [sub_add_cancel] at hm
  have hn := Expanded.add (expanded_mul (mono_four ..) (by norm_num) hx hm) hy
  rw [sub_mul,one_mul,sub_add_sub_cancel] at hn
  exact hn.relax hb

theorem three_rapid (hk : 1 ≤ (k:ℝ))
    (hx : swift a r k X) (hy : swift a r k Y) (hz : swift a r k Z) :
    Expanded d (fourBalls a r) 12 (X*Y*Z-1) (exp (-12*k)) := by
  have hm : exp (-50*k) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hp : 0 < exp (-50*k) := exp_pos _
  have h₁ := rapid_multiply (z := 3*exp (-50*k)) hx hy (by nlinarith)
  apply rapid_multiply h₁ hz
  have h₂ : 7 ≤ exp (38*k) := by linarith [add_one_le_exp (38*k)]
  have he : exp (-12*k) = exp (38*k)*exp (-50*k) := by rw [← exp_add]; congr 1; ring
  rw [he]; nlinarith

theorem pretrial_second (hh : RangeOK h r k) (hb : 1 ≤ B) (hk : rateCost A B ≤ k)
    (hf : IsUnit F) (hc : SectorCuts G₀ T m) (he : Equations a h r k A B F T m)
    (hr : 60*h < r) :
    Expanded d (fourBalls a r) 12 (localRel F T h r - 1) (exp (-12*k)) := by
  have h₁ := charge_rapid hh hb hk rfl he.trunc
  have h₂ := charge_rapid hh hb hk rfl (he.smear hr)
  have h₃ := charge_rapid hh hb hk rfl (he.circle hr)
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by have := hh.large; omega)
  have hh' := three_rapid hk' h₁ h₂ h₃
  rw [chain_diff hf hc.truncated] at hh'
  rw [← clean_rel hf,trimmedF,ite_eq_right (not_le.mpr hr)]
  exact hh'

theorem at_trial (hh : RangeOK h r k) (ha : 0 ≤ A) (hb : 1 ≤ B) (hk : rateCost A B ≤ k)
    (hf : IsUnit F) (hc : SectorCuts G₀ T m) (hs : Lists a h r k T m)
    (he : Equations a h r k A B F T m) :
    AtTrial a h k r F T (2*growth (rateCost A B)) :=
  ⟨pretrial_first hh ha hb hf hc hs he, pretrial_second hh hb hk hf hc he⟩

end TwoD.J
