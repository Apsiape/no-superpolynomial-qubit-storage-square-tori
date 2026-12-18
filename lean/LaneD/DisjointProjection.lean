import LaneD.Subspace
import LaneB.PatchProduct
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

variable {p q : Panel d} {X : Op (Config d × κ)} {A B : Alg d}

theorem lhs_supp (ha : Supported d p.patch A) : Supported d p.region (lhsOp p A) :=
  sup_mul (sup_mul p.ls (supported_mono p.inside ha)) (supported_inverse p.left p.ls)

theorem rhs_supp (ha : Supported d p.patch A) : Supported d p.region (rhsOp p A) :=
  sup_mul (sup_mul (supported_inverse p.right p.rs) (supported_mono p.inside ha)) p.rs

theorem lift_disjoint {u v : Finset S} (hd : Disjoint u v) (ha : Supported d u A)
    (hb : Supported d v B) : Commute (liftR κ A) (liftR κ B) := by
  change _ * _ = _ * _
  rw [← lift_mul,← lift_mul,((supported_prod _ _ _ _ ha hb).2 hd).eq]

theorem preserve_panel (h : Intertwines p X) {v : Finset S} (hd : Disjoint p.region v)
    (ha : Supported d v A) (hb : Supported d v B) :
    Intertwines p (liftR κ A * X * liftR κ B) := by
  intro T ht
  have hl := lift_disjoint (κ := κ) hd (lhs_supp (p := p) ht) ha
  have hr := lift_disjoint (κ := κ) hd (rhs_supp (p := p) ht) hb
  rw [← mul_assoc,← mul_assoc,hl.eq,mul_assoc _ _ X,h T ht]
  simp only [mul_assoc,hr.eq]

theorem panel_bimodule {v : Finset S} (hd : Disjoint p.region v)
    (ha : Supported d v A) (hb : Supported d v B) (x : HSVec (Config d × κ)) :
    (panelSpace κ p).starProjection (vecHS (liftR κ A * unvec x * liftR κ B)) =
      vecHS (liftR κ A * unvec ((panelSpace κ p).starProjection x) * liftR κ B) := by
  apply projection_twoSided (panelSpace κ p) (liftR κ A) (liftR κ B)
  · exact fun _ hx => preserve_panel hx hd ha hb
  · rw [← lift_adj,← lift_adj]
    exact fun _ hx => preserve_panel hx hd (sup_star ha) (sup_star hb)

theorem panel_preserves (hd : Disjoint p.region q.region)
    {x : HSVec (Config d × κ)} (hx : x ∈ panelSpace κ q) :
    (panelSpace κ p).starProjection x ∈ panelSpace κ q := by
  intro T ht
  have hl := panel_bimodule hd (lhs_supp (p := q) ht) (sup_one d q.region) x
  have hr := panel_bimodule hd (sup_one d q.region) (rhs_supp (p := q) ht) x
  change Intertwines q (unvec x) at hx
  rw [B.lift_one,mul_one,mul_one,hx T ht] at hl
  rw [B.lift_one,one_mul,one_mul] at hr
  exact vec_inj (hl.symm.trans hr)

theorem projections_commute (hd : Disjoint p.region q.region) (x : HSVec (Config d × κ)) :
    (panelSpace κ p).starProjection ((panelSpace κ q).starProjection x) =
      (panelSpace κ q).starProjection ((panelSpace κ p).starProjection x) :=
  stable_projection (panelSpace κ p) (panelSpace κ q).starProjection
    (panelSpace κ q).starProjection (map_sub _) (Submodule.inner_starProjection_left_eq_right _)
    (fun _ hx => panel_preserves hd.symm hx) (fun _ hx => panel_preserves hd.symm hx) x

theorem panel_form (p : Panel d) (X : Op (Config d × κ)) :
    Intertwines p X ↔ ∃ Y : Op (Config d × κ), Outside (d := d) p.patch Y ∧
      X = liftR κ p.L * Y * liftR κ p.R := by
  have hl : liftR κ p.L⁻¹ * liftR κ p.L = 1 := by rw [← lift_mul,inv_l p.left,B.lift_one]
  have hl' := mul_eq_one_comm.mp hl
  have hr : liftR κ p.R⁻¹ * liftR κ p.R = 1 := by rw [← lift_mul,inv_l p.right,B.lift_one]
  have hr' := mul_eq_one_comm.mp hr
  constructor
  · intro h
    refine ⟨liftR κ p.L⁻¹ * X * liftR κ p.R⁻¹,fun A ha => ?_,?_⟩
    · have he := congrArg (fun Z => liftR κ p.L⁻¹ * Z * liftR κ p.R⁻¹) (h A ha)
      simp only [lhsOp,rhsOp,lift_mul,mul_assoc] at he
      rw [← mul_assoc (liftR κ p.L⁻¹),hl,one_mul,hr',mul_one] at he
      change _ * _ = _ * _
      simpa only [mul_assoc] using he
    · simp only [mul_assoc]
      rw [← mul_assoc (liftR κ p.L),hl',one_mul,hr,mul_one]
  · rintro ⟨Y,h,rfl⟩ A ha
    simp only [lhsOp,rhsOp,lift_mul,mul_assoc]
    rw [← mul_assoc (liftR κ p.L⁻¹),hl,one_mul,← mul_assoc (liftR κ p.R) (liftR κ p.R⁻¹),
      hr',one_mul,← mul_assoc (liftR κ A) Y,(h A ha).eq,mul_assoc]

end TwoD.D
