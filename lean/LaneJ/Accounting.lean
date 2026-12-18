import LaneJ.ReadError
import LaneJ.PerCost
import LaneJ.Commutators

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {L n h d₀ z : ℕ} {g : Mesh L n h} {hn : 100 ∣ n} {d : Sites (Torus L)}
    {β C c D R δ N θ κ₀ : ℝ} {J r : ℝ} {f : Frame d n} {W X Y : Alg d} {t : PerRates}
set_option maxHeartbeats 1200000

theorem rotated_hc (U : Matrix.unitaryGroup ι ℂ) {X : Op ι} (hx : HC X) :
    HC (rotate U X) := by
  refine ⟨?_,(NonUnitalStarAlgHom.norm_apply_le _ X).trans hx.2⟩
  show star (rotate U X) = _
  rw [← map_star]
  exact congrArg _ hx.1

theorem rotated_defect (U : Matrix.unitaryGroup ι ℂ) (W X : Op ι) :
    defect (rotate U W) (rotate U X) = defect W X := by
  rw [defect,bracket,← map_mul,← map_mul,← map_sub,rotate_hs]; rfl

theorem rotated_test (U : Matrix.unitaryGroup ι ℂ) (W X Y : Op ι) :
    rightNorm (rotate U W) (bracket (rotate U X) (rotate U Y)) =
    rightNorm W (bracket X Y) := by
  rw [rightNorm,bracket,← map_mul,← map_mul,← map_sub,← map_mul,rotate_hs]; rfl

theorem fixed_volume (L : ℕ) : vol (Torus L) = volume L := by
  simp [vol,volume,Torus,pow_two]

theorem count_le (g : Mesh L n h) (hh : 0 < h) :
    (Fintype.card (GroupIdx n):ℝ) ≤ volume L :=
  Nat.cast_le.mpr (mesh_count g hh)

theorem fixed_budget (hc : 1 ≤ C) (hc' : 0 < c) (hd : 0 < D) (hD : R ≤ c*D)
    (hh : 0 < h) (he : h = width D (volume L))
    (q : Ready t D (volume L) R) (hp : Perimeter t h f) (hx : Exterior g W f C)
    (hδ : 0 ≤ δ) (hu : δ ≤ 1) (hb : δ ≤ C*Real.exp (-c*(h:ℝ))) {x : ℝ} (hX : 0 ≤ x) :
    Budget g (rotate f.basis W) f.ω δ (C*(volume L)^(-R)) (volume L)
      (bank C D (volume L) x R) := by
  have hn : 1 ≤ volume L := by linarith [q.large]
  have hc0 : 0 < C := by linarith
  have hn0 : 0 < volume L := by linarith
  subst h
  refine ⟨hh,count_le g hh,hx.state,hx.unit,pass_cut q hp hx,by positivity,
    plain_root_cost hc hn hX,hδ,hu,?_⟩
  have hs := small_exp hd.le hn hc'.le hD
  exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (hb.trans (mul_le_mul_of_nonneg_left hs hc0.le)) hn0.le)).trans (root_cost hc hn hX)

theorem fixed_island (hc : 1 ≤ C) (hc' : 0 < c) (hd : 0 < D) (hD : R ≤ c*D)
    (hr : 0 ≤ R) (he : h = width D (volume L)) (hn : 1 ≤ volume L)
    (hi : Islands h islandCap W f θ C c) (F : Tests d) (hx : HC X)
    {x : ℝ} (hX : grad F W X ^ θ ≤ x) :
    Avoid h (rotate f.basis W) (rotate f.basis X) (bank C D (volume L) x R) := by
  intro s hs
  obtain ⟨A,ha,hb,hu⟩ := hi F X hx s hs
  refine ⟨A,ha,hb,hu.trans ?_⟩
  have hx0 := (Real.rpow_nonneg (grad_nonneg F W X) θ).trans hX
  have hN : 0 < volume L := by linarith
  have hc0 : 0 < C := by linarith
  subst h
  unfold islandErr
  exact le_trans (by gcongr) (island_cost hc hc' hd.le hn hx0 hr hD)

theorem fixed_energy (hc : 1 ≤ C) (hd : 0 < D) (hn : 1 ≤ volume L) (hk : κ₀ ≤ C)
    (he : defect W X ≤ κ₀*vol (Torus L)*N) {x : ℝ} (hN : 0 ≤ N) (hx : N ≤ x) :
    defect (rotate f.basis W) (rotate f.basis X) ≤ bank C D (volume L) x R := by
  have hp : 0 < C := by linarith
  have hv : 0 < volume L := by linarith
  rw [rotated_defect]
  rw [fixed_volume] at he
  exact he.trans (le_trans (by gcongr) (energy_cost hc hd.le hn (hN.trans hx)))

theorem one_instance (hc : 1 ≤ C) (hc' : 0 < c) (hd : 0 < D) (hD : R ≤ c*D)
    (hr : 0 ≤ R) (hh : 0 < h) (he : h = width D (volume L))
    (q : Ready t D (volume L) R) (hp : Perimeter t h f) (hx : Exterior g W f C)
    (hi : Islands h islandCap W f θ C c)
    (hδ : 0 ≤ δ) (hu : δ ≤ 1) (hb : δ ≤ C*Real.exp (-c*(h:ℝ))) (hv : Displays g hn δ f.ω)
    (hθ : 0 < θ) (hk : κ₀ ≤ C) (F : Tests d) (hX : HC X) (hY : HC Y)
    (dx : defect W X ≤ κ₀*vol (Torus L)*(grad F W X)^θ)
    (dy : defect W Y ≤ κ₀*vol (Torus L)*(grad F W Y)^θ) :
    let B := bank C D (volume L) ((grad F W X + grad F W Y)^θ) R
    rightNorm W (bracket X Y) ≤ 6*((1+4*volume L)*(12*B)) + 2*B := by
  have hn1 : 1 ≤ volume L := by linarith [q.large]
  have hx0 := grad_nonneg F W X
  have hy0 := grad_nonneg F W Y
  have hx1 := Real.rpow_le_rpow hx0 (le_add_of_nonneg_right hy0) hθ.le
  have hy1 := Real.rpow_le_rpow hy0 (le_add_of_nonneg_left hx0) hθ.le
  rw [← rotated_test f.basis]
  exact to_original hv
    (fixed_budget hc hc' hd hD hh he q hp hx hδ hu hb (Real.rpow_nonneg (add_nonneg hx0 hy0) θ))
    (rotated_hc _ hX) (rotated_hc _ hY)
    (fixed_energy hc hd hn1 hk dx (Real.rpow_nonneg hx0 _) hx1)
    (fixed_energy hc hd hn1 hk dy (Real.rpow_nonneg hy0 _) hy1)
    (fixed_island hc hc' hd hD hr he hn1 hi F hX hx1)
    (fixed_island hc hc' hd hD hr he hn1 hi F hY hy1)

end TwoD.J
