import LaneB.Avoidance
import LaneB.IslandWindow
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {τ μ : Type} [Fintype τ] [DecidableEq τ] [Fintype μ] [DecidableEq μ]

def inBasis (q : μ ≃ ι) (X : Op ι) := X.submatrix q q

theorem inBasis_one (q : μ ≃ ι) : inBasis q 1 = 1 := by
  ext i j
  simp [inBasis,Matrix.one_apply]

theorem inBasis_mul (q : μ ≃ ι) (X Y : Op ι) :
    inBasis q (X*Y) = inBasis q X * inBasis q Y := (Matrix.submatrix_mul_equiv ..).symm

theorem inBasis_adj (q : μ ≃ ι) (X : Op ι) :
    inBasis q Xᴴ = (inBasis q X)ᴴ := rfl

theorem inBasis_sum (q : μ ≃ ι) (X : τ → Op ι) :
    inBasis q (∑ i, X i) = ∑ i, inBasis q (X i) := by
  ext i j
  simp [inBasis,Matrix.sum_apply]

theorem inBasis_back (q : μ ≃ ι) (X : Op μ) : inBasis q (inBasis q.symm X) = X := by
  ext i j
  simp [inBasis]

theorem inBasis_le (q : μ ≃ ι) {X Y : Op ι} (h : X ≤ Y) : inBasis q X ≤ inBasis q Y :=
  Matrix.le_iff.mpr ((Matrix.le_iff.mp h).submatrix q)

def inFamily (q : μ ≃ ι) (V : τ → Op ι) := fun j => inBasis q (V j)

theorem inBasis_push (q : μ ≃ ι) (V : τ → Op ι) (X : Op ι) :
    pushState (inFamily q V) (inBasis q X) = inBasis q (pushState V X) := by
  simp only [pushState,inBasis_sum,inBasis_mul,inBasis_adj,inFamily]

theorem inBasis_pull (q : μ ≃ ι) (V : τ → Op ι) (X : Op ι) :
    pull (inFamily q V) (inBasis q X) = inBasis q (pull V X) := by
  simp only [pull,inBasis_sum,inBasis_mul,inBasis_adj,inFamily]

theorem inBasis_close (q : μ ≃ ι) {X Y : Op ι} {a : ℝ} (h : Close a X Y) :
    Close a (inBasis q X) (inBasis q Y) :=
  ⟨Matrix.PosSemidef.submatrix h.1 q,Matrix.PosSemidef.submatrix h.2 q⟩

theorem reduced_basis (q : μ ≃ (ι × κ)) {a : ℝ} (ha : 0 ≤ a) {C : Op (ι × κ)}
    (hc : Close a (trOut (Cᴴ*C)) 1) :
    pull (inFamily q (reduced a C)) 1 ≤ 1 ∧ ‖1 - pull (inFamily q (reduced a C)) 1‖ ≤ 2*a := by
  have he : Close a (pull (discardCols C) 1) 1 := by
    rw [discard_pull,mul_one]
    simpa only [lift_one] using (close_lift (κ := κ) hc)
  have h := inBasis_close q he
  rw [← inBasis_pull,inBasis_one] at h
  exact normal_family ha h

theorem reduced_avoids (q : μ ≃ (ι × κ)) {a : ℝ} (ha : 0 ≤ a) (C : Op (ι × κ)) (X : Op μ) :
    ∃ Y : Op ι, pull (inFamily q (reduced a C)) X = inBasis q (liftR κ Y) := by
  obtain ⟨Y,hY⟩ := reduced_range ha C (inBasis q.symm X)
  exact ⟨Y,by rw [← hY,← inBasis_pull,inBasis_back]⟩

theorem reduced_stationary (q : μ ≃ (ι × κ)) {W : Op μ} {D C : Op (ι × κ)}
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hw : hs W = 1) (hd : 0 ≤ D)
    (hr : Close b (amp C (liftR κ (trOut D))) D)
    (hl : W*Wᴴ ≤ (1+c) • inBasis q D) (hu : inBasis q D ≤ (1+c) • (W*Wᴴ)) :
    AlmostFixed (inFamily q (reduced a C)) W (Real.sqrt ((1+c)*(1+b)*(1+c)-1)) := by
  apply stationarity_transfer hw hc hb _ hl hu
  rw [inBasis_push]
  exact inBasis_le q (discarded_one ha hd hb hr)


end TwoD.B
