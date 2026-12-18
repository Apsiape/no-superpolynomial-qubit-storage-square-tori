import LaneB.ExpSmall
import LaneB.BandWindows
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
set_option linter.unusedSectionVars false
open TwoD.J

variable {f g R : ℕ → ℝ} {q : ℝ}

theorem ExpSmall.add_const_mul (h : ExpSmall f) (c : ℝ) (j : ExpSmall g) :
    ExpSmall (fun k => (c+g k)*f k) := by
  simp only [add_mul]
  exact (h.scale c).add (j.mul h)

theorem ExpSmall.mul_const_add (h : ExpSmall f) (c : ℝ) (j : ExpSmall g) :
    ExpSmall (fun k => f k*(c+g k)) := by
  simp only [mul_add]
  exact (h.times c).add (h.mul j)

theorem ExpSmall.cube (h : ExpSmall f) :
    ExpSmall (fun k => ((k:ℝ)^3)*f k) := by
  simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using h.linear.linear.linear

theorem ExpSmall.split (h : ExpSmall f) (u : ℝ) :
    ExpSmall (fun k => (splitCost (k^3) u)^2 * f k) := by
  have hp {g : ℕ → ℝ} (hg : ExpSmall g) :
      ExpSmall (fun k => splitCost (k^3) u * g k) := by
    have he (k : ℕ) : splitCost (k^3) u * g k =
        8*gaussFactor (3*u)*((k:ℝ)^3*g k) + 9*gaussFactor (3*u)*g k := by
      unfold splitCost
      push_cast
      ring
    simp only [he]
    exact (hg.cube.scale _).add (hg.scale _)
  simp only [pow_two,mul_assoc]
  exact hp (hp h)

theorem time_small (hq : 0 < q) (hr : ∀ k, R k = q*k) :
    ExpSmall (fun k => Real.exp (-1*R k)) := by
  simpa only [hr,neg_mul,one_mul] using small_expRate hq

theorem disk_small (hf : ExpSmall f) :
    ExpSmall (fun k => 192*Real.sqrt (diskError (f k))) :=
  (((hf.scale (2*diskCost)).scale (Real.exp 1)).root).scale 192

theorem short_small (hf : ExpSmall f) (hg : ExpSmall g) :
    ExpSmall (fun k => shortErr (f k) (g k)) :=
  (((hf.mul_const_add 1 hf).add hf).add (hf.scale 2)).add (hg.scale 2)

theorem smear_small (hf : ExpSmall f) (ht : ExpSmall (fun k => Real.exp (-1*R k)))
    (y B v : ℝ) : ExpSmall (fun k => smearError y (f k) B v 1 (R k)) :=
  (hf.times _).add ((ht.scale B).times _)

theorem column_small (hf : ExpSmall f) (hg : ExpSmall g)
    (ht : ExpSmall (fun k => Real.exp (-1*R k))) :
    ExpSmall (fun k => gramTol (f k) (g k) 1 (R k)) :=
  smear_small ((hg.scale 2).add ((disk_small hf).scale 2)) ht _ _ _

theorem register_small (hf : ExpSmall f) (hg : ExpSmall g)
    (ht : ExpSmall (fun k => Real.exp (-1*R k))) (M : ℝ) :
    ExpSmall (fun k => bandTol (f k) (g k) (Real.exp (2*M)) (2*M) 1 (R k)) :=
  smear_small (short_small hg (disk_small hf)) ht _ _ _

theorem small_window {a : ℕ → ℝ} (ha : ExpSmall a) (hq : 0 < q) (M : ℝ)
    (hr : ∀ k, R k = q*k) :
    ∃ c : ℕ → ℝ, ExpSmall c ∧ (∀ k, 0 < c k) ∧
    ∀ᶠ k : ℕ in atTop, 2*diskCost*c k ≤ 1 ∧ 1 ≤ R k ∧ a k ≤ c k ∧
      2*M ≤ c k * Real.exp (R k) := by
  obtain ⟨p,hp,h⟩ := ha.bound
  let u := min p (q/2)
  have hu : 0 < u := lt_min hp (half_pos hq)
  have hd : 0 < q-u := by unfold u; linarith [min_le_right p (q/2)]
  refine ⟨_,small_expRate hu,fun _ => Real.exp_pos _,?_⟩
  filter_upwards [((small_expRate hu).scale (2*diskCost)).below zero_lt_one,
    (tendsto_natCast_atTop_atTop.const_mul_atTop hq).eventually (eventually_ge_atTop 1), h,
    (tendsto_natCast_atTop_atTop.const_mul_atTop hd).eventually (eventually_ge_atTop (2*M))]
      with k hc hk he hm
  rw [hr]
  refine ⟨hc.le,hk,he.trans (Real.exp_le_exp.mpr ?_),?_⟩
  · exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg _)
  · rw [← Real.exp_add]
    apply le_trans _ (Real.add_one_le_exp _)
    change 2*M ≤ (q-u)*(k:ℝ) at hm
    linarith

end TwoD.B

