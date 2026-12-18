import LaneB.CutRows
import LaneB.BandWindows
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
set_option linter.unusedSectionVars false
open TwoD.J
variable {ι S : Type} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] {d : Sites S}
variable {L h r k n : ℕ} {e : Sites (Torus L)} {a : Axes (Torus L)} {o : Torus L}
  {H : ℝ}


def lens (H : ℝ) := 2*(8*H)

def radialCost (H : ℝ) := binCost H H (rowCap H)

def radialBall (H : ℝ) := ballCost (Real.exp (lens H)) (lens H) H

def radialLoad (H : ℝ) := echoCost ⌈H⌉₊ (radialBall H+1) (2*lens H) (radialCost H)

def radialShort (H : ℝ) (k : ℕ) := shortCost ⌈H⌉₊ (radialBall H) (2*lens H) (radialCost H) k

def radialRate (H : ℝ) := 4000 + 2*(8*lens H)

def radialSpeed (H : ℝ) := realSpeed ⌈H⌉₊ H H ⌈H⌉₊ (radialRate H + 2*lens H + 1)

def radialDelay (H : ℝ) := 2*(speedPair ⌈H⌉₊ H H ⌈H⌉₊ (radialRate H) (2*lens H) + 1)

def radialReach (H : ℝ) := 4*(radialDelay H + radialSpeed H)

def radialBase (H : ℝ) := baseLog (Real.exp (lens H)) (lens H) (radialReach H)

def radialTail (H : ℝ) := |2*radialBase H + (radialSpeed H + radialSpeed H) + 2|

def radialLong (H : ℝ) :=
  echoExponent ⌈H⌉₊ (radialBall H) (2*lens H) (radialCost H)
    (radialBase H) (8*lens H) (radialTail H)

def radialTime (H : ℝ) (k : ℕ) := (k:ℝ) / radialDelay H

theorem delay_pos (H : ℝ) : 0 < radialDelay H := by
  unfold radialDelay speedPair realSpeed
  positivity

theorem radial_nn (hH : 1 ≤ H) (k : ℕ) :
    0 ≤ radialShort H k ∧ 0 ≤ radialLong H ∧ 0 ≤ radialTime H k := by
  have hk : 0 ≤ lens H := by unfold lens; linarith
  have hc : 0 ≤ radialCost H := binCost_nn _ _ _
  have hb : 0 ≤ radialBall H := sq_nonneg _
  have ht : 0 ≤ radialTail H := abs_nonneg _
  have hd := delay_pos H
  have hs : 0 ≤ radialSpeed H := abs_nonneg _
  have hf : 0 ≤ radialBase H := by unfold radialBase baseLog radialReach; positivity
  unfold radialShort shortCost radialLong echoExponent echoCost radialTime
  exact ⟨by positivity,by positivity,by positivity⟩

theorem radial_sight (hH : 1 ≤ H) (hk : 10000*(⌈H⌉₊+1) ≤ k) (i : ℕ) :
    (k:ℝ) + 2*(i:ℝ) ≤ radialRate H * sight k i := by
  have hg : 4000 ≤ radialRate H := by unfold radialRate lens; linarith
  apply le_trans _ (mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg _))
  exact_mod_cast (show k + 2*i ≤ 4000*sight k i by unfold sight; omega)

def radialTest (A B : Alg e) (π : Alg e →L[ℂ] Op ι) (D : Op ι)
    (a : Axes (Torus L)) (r k : ℕ) (lo : Bool) (H : ℝ) :=
  EchoWindow A B π D (radialShort H k) (radialTime H k) (radialLong H) ∧
    ∀ t : ℝ, |t| ≤ radialTime H k → ∃ U ∈ unitary (Alg e),
      Supported e (cutZone a r k lo) U ∧ ‖echo A B t-U‖ ≤ radialShort H k*|t|

set_option maxHeartbeats 950000 in
theorem radial_test (ha : Axial a o) {F : Interaction e} (hf : Sheet ⌈H⌉₊ H H ⌈H⌉₊ F)
    (hH : 1 ≤ H) (hk : 10000*(⌈H⌉₊+1) ≤ k) (hw : 8*radialLoad H ≤ k)
    {lo : Bool} {u v : Fin F.count → Bool}
    (hi : ∀ i, u i ≠ v i → i ∈ cutIndices F (cutPart a r k lo))
    {π : Alg e →L[ℂ] Op ι} (hπ : TwoD.B.Visible π) {D : Op ι} (hd : IsUnit D)
    (ht : WindowTests (e := e) π D (8*H))
    (hc : ∀ X, Supported e (cutZone a r k lo) X → Commute (π X) D) :
    radialTest (energy (prune F u)) (energy (prune F v)) π D a r k lo H := by
  obtain ⟨b,hb,hu,hr⟩ := cut_rows ha hf hk lo r
  have hS : 0 ≤ radialSpeed H := abs_nonneg _
  have hD := delay_pos H
  have hF : 0 ≤ radialReach H := by unfold radialReach; positivity
  have hn : 0 ≤ radialTail H := abs_nonneg _
  have hB : 0 ≤ lens H := by unfold lens; linarith
  have hG : 0 ≤ radialRate H := by unfold radialRate; positivity
  have he : 2*(radialBase H + 8*lens H*radialTail H) +
      (radialSpeed H + radialSpeed H) + 2 ≤ radialRate H*radialTail H := by
    have h : 2*radialBase H + (radialSpeed H + radialSpeed H) + 2 ≤ radialTail H :=
      le_abs_self _
    unfold radialRate
    linarith
  refine window_four hf hi ?_ hπ hd (Real.exp_pos (lens H)) hB hG hF hn ht hb
    (j := fun i => sight k (b i)) hu hc (fun i _ => radial_sight hH hk _)
    hw le_rfl (M := radialSpeed H) le_rfl he ?_
  · intro i h
    obtain ⟨x,hx,_⟩ := (break_points (Finset.mem_filter.mp h).2).1
    exact ⟨x,hx⟩
  · intro t h
    exact cut_reach ha hr hD.le (by rw [mul_comm]; exact (div_le_iff₀ hD).mp h)

theorem prune_all (F : Interaction d) : energy (prune F (fun _ => true)) = energy F := by
  simp [energy,prune,factorAt]
  rfl

theorem radial_pair (ha : Axial a o) {F : Interaction e} (hf : Sheet ⌈H⌉₊ H H ⌈H⌉₊ F)
    (hH : 1 ≤ H) (hk : 10000*(⌈H⌉₊+1) ≤ k) (hw : 8*radialLoad H ≤ k)
    {lo : Bool} {π : Alg e →L[ℂ] Op ι} (hπ : TwoD.B.Visible π) {D : Op ι} (hd : IsUnit D)
    (ht : WindowTests (e := e) π D (8*H))
    (hc : ∀ X, Supported e (cutZone a r k lo) X → Commute (π X) D) :
    let B := energy (parted F (cutPart a r k lo))
    radialTest (energy F) B π D a r k lo H ∧ radialTest B (energy F) π D a r k lo H := by
  have hi : ∀ i, true ≠ retainSide F (cutPart a r k lo) i →
      i ∈ cutIndices F (cutPart a r k lo) := by
    intro i he
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    by_contra h
    exact he (by simp [retainSide,h])
  dsimp only [parted]
  rw [← prune_all F]
  exact ⟨radial_test ha hf hH hk hw (u := fun _ => true) hi hπ hd ht hc,
    radial_test ha hf hH hk hw (v := fun _ => true) (fun i he => hi i (Ne.symm he)) hπ hd ht hc⟩

end TwoD.B

