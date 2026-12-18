import LaneB.ColumnCompare
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

def revolve (Q : Op ι) (X : Op (ι × κ)) := liftR κ Q * X * liftR κ Qᴴ

theorem column_triangle (X Y Z : Op (ι × κ)) :
    column (X-Z) ≤ column (X-Y) + column (Y-Z) := by
  simp only [column,map_sub]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem column_symm (X Y : Op (ι × κ)) : column (X-Y) = column (Y-X) := by
  simp only [column,map_sub,norm_sub_rev (stack X)]

theorem revolve_contraction {Q : Op ι} (hq : Q ∈ unitary (Op ι)) (X : Op (ι × κ)) :
    column (revolve Q X) ≤ column X := by
  apply (column_right _ _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) (unitary_bound (unitary_star hq))).trans
  exact (column_left _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (unitary_bound (lift_unitary hq)))

theorem revolve_continuity {Q : Op ι} (hq : Q ∈ unitary (Op ι)) (X Y : Op (ι × κ)) :
    column (revolve Q X - revolve Q Y) ≤ column (X-Y) := by
  have h := revolve_contraction hq (X-Y)
  rwa [revolve,mul_sub,sub_mul] at h

theorem revolve_fixed {Q : Op ι} (hq : Q ∈ unitary (Op ι)) {X : Op (ι × κ)}
    (hc : Commute (liftR κ Q) X) : revolve Q X = X := by
  rw [revolve,hc.eq,mul_assoc,← lift_mul,show Q * Qᴴ = 1 from hq.2,lift_one,mul_one]

theorem revolve_close {Q U : Op ι} (hq : Q ∈ unitary (Op ι)) (hu : U ∈ unitary (Op ι))
    {X Y : Op (ι × κ)} (hx : column X ≤ 1) (hc : Commute (liftR κ U) Y) :
    column (revolve Q X - X) ≤ 2 * ‖Q-U‖ + 2 * column (X-Y) := by
  apply (column_triangle _ (revolve U X) _).trans
  rw [two_mul,two_mul]
  apply add_le_add
  · apply (column_compare (lift_unitary hu) hq hx).trans
    rw [← lift_sub]
    exact add_le_add (lift_norm _) le_rfl
  · apply (column_triangle _ (revolve U Y) _).trans
    apply add_le_add (revolve_continuity hu X Y)
    rw [revolve_fixed hu hc,column_symm]

theorem short_change {G H Y : Op ι} {W : Op (ι × κ)}
    (hg : IsUnit G) (hh : IsUnit H) (hy : IsUnit Y) (hw : IsUnit W)
    (hY : Y.IsHermitian) (hW : W.IsHermitian) (hp : trOut (Wᴴ * W) = Yᴴ * Y) :
    column (shortRec G Y W - shortRec H Y W) ≤
      ‖zPolar (liftR κ G * W) - zPolar (liftR κ H * W)‖ + ‖zPolar (G*Y) - zPolar (H*Y)‖ := by
  rw [short_last hg hy hw hY hW,short_last hh hy hw hY hW]
  exact column_compare (zPolar_unitary ((lift_unit hh).mul hw)) (zPolar_unitary (hg.mul hy))
    (column_one _ (core_gram hy hp))

end TwoD.B
