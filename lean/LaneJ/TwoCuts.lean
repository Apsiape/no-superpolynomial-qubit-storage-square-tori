import LaneJ.CostD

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


variable {u l : ℝ}

theorem window_mono {X Y : Op ι} (hp : Y.PosSemidef) (hx : orderWindow A B X Y)
    (hl : l ≤ A) (hu : B ≤ u) : orderWindow l u X Y :=
  ⟨psd_iff.mpr ((scale_m hl hp.nonneg).trans (psd_iff.mp hx.1)),
   psd_iff.mpr ((psd_iff.mp hx.2).trans (scale_m hu hp.nonneg))⟩

theorem transpose_order {X Y : Op ι} (h : X ≤ Y) : Xᵀ ≤ Yᵀ := by
  rw [Matrix.le_iff] at *
  rw [← transpose_sub]
  exact h.transpose

theorem inside31 {X Y : Op ι} (V : Op ι) (h : orderWindow l u (posSquare X) (posSquare Y)) :
    orderWindow l u (fullInput V X) (fullInput V Y) := by
  simp only [orderWindow,psd_iff,fullInput] at *
  have hl := transpose_order (amp_mono V h.1)
  have hu := transpose_order (amp_mono V h.2)
  simpa only [Matrix.mul_smul, Matrix.smul_mul,transpose_smul] using And.intro hl hu

def fastErr (k : ℕ) := exp (-50*(k:ℝ))
def slowLog (A B : ℝ) (k : ℕ) := 2*(ampCost A B*k)

theorem fast_small (hk : 1 ≤ (k:ℝ)) : fastErr k ≤ 1/50 := by
  rw [fastErr,neg_mul,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith [add_one_le_exp (50*(k:ℝ))]

theorem compare_A (hh : RangeOK h r k) (ha : 0 ≤ A) (hb : 1 ≤ B)
    (hk : rateCost A B ≤ k) (hc : SectorCuts G₀ T m) (he : Equations a h r k A B F T m) :
    orderWindow (trialLo h r (3*fastErr k) (slowLog A B k))
      (trialHi h r (3*fastErr k) (slowLog A B k)) (fullInput m.A0 m.FA) (fullInput m.A0 m.HA) := by
  apply inside31
  unfold trialLo trialHi
  split
  · rename_i hr
    have hw : steep (.hat (shorter h r)) = true := by simp [shorter,not_lt.mpr hr,steep]
    have hx := charge_rapid hh hb hk hw he.hatA
    have ht := fast_small (k := k) (by exact_mod_cast (show 1 ≤ k by have := hh.large; omega))
    exact ratio_small _ _ hc.a (by linarith) (expanded_norm (by norm_num) hx)
  · have hx := twice_mono (charge_pair hh ha hb he.hatA) (B := ampCost A B)
      (by have := large_rate ha hb; unfold ampCost growth; linarith)
    exact ratio_by_both _ _ hc.a (expanded_norm (by norm_num) hx.2.1)
      (expanded_norm (by norm_num) hx.2.2) hx.1

theorem bracket_sq (X Y : Op ι) : bracketB X Y = posSquare (X*Y) := by
  simp only [bracketB,posSquare,conjTranspose_mul,mul_assoc]

theorem compare_B (hh : RangeOK h r k) (hb : 1 ≤ B) (hk : rateCost A B ≤ k)
    (hc : SectorCuts G₀ T m) (he : Equations a h r k A B F T m) (hp : Trail d a k i P r) :
    Close (3*fastErr k) (bracketB m.FB (T.Fr*P)) (bracketB m.HB (T.Fr*P)) := by
  have hd := charge_rapid hh hb hk rfl he.hatB
  have ht := fast_small (k := k) (by exact_mod_cast (show 1 ≤ k by have := hh.large; omega))
  have hi := trail_unit hp
  rw [bracket_sq,bracket_sq]
  apply ratio_small _ _ (hc.b.mul (hc.fr.mul hi)) (by linarith)
  rw [inv_prod hc.b (hc.fr.mul hi),inv_prod hc.fr hi]
  simpa only [mul_assoc,fastErr] using move_difference hp hd

theorem compare_both (hh : RangeOK h r k) (ha : 0 ≤ A) (hb : 1 ≤ B)
    (hk : rateCost A B ≤ k) (hf : IsUnit F) (hc : SectorCuts G₀ T m)
    (hs : Lists a h r k T m) (he : Equations a h r k A B F T m)
    (hsu : FourSupport a r F A) (hp : Trail d a k i P r) :
    CutTests h r T m P (3*fastErr k) (slowLog A B k) := by
  refine ⟨compare_A hh ha hb hk hc he,?_,compare_B hh hb hk hc he hp⟩
  unfold trialLo trialHi
  split
  · rename_i hr
    rw [before_early hs hr]
    apply window_mono (A := 1) (B := 1) (posSemidef_self_mul_conjTranspose _)
    · simp [orderWindow,psd_iff,posSquare]
    · exact sub_le_self _ (by unfold fastErr; positivity)
    · exact le_add_of_nonneg_right (by unfold fastErr; positivity)
  · rename_i hr
    exact compare_D hh ha hb hf hc hs he hsu (not_le.mp hr) hp

end TwoD.J
