import LaneJ.Inputs
import LaneB.PrunedWindow
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
set_option linter.unusedSectionVars false
open TwoD.J
variable {L h r k n : ℕ} {e : Sites (Torus L)} {a : Axes (Torus L)} {o : Torus L}
  {H : ℝ}


structure Axial (a : Axes (Torus L)) (o : Torus L) : Prop where
  radius : ∀ x, a.R x = torusDist o x
  depth : ∀ x, a.d x = min (cycleDist o.1 x.1) (cycleDist o.2 x.2)

theorem chart_axial (g : Mesh L n h) (f : TwoD.J.Frame e n) (i : Torus n) :
    Axial (chart g f i) (corner g i) := ⟨fun _ => rfl,fun _ => rfl⟩

theorem axial_move (ha : Axial a o) (x y : Torus L) :
    a.R x ≤ a.R y + torusDist x y ∧ a.d x ≤ a.d y + torusDist x y := by
  rw [ha.radius, ha.radius, ha.depth, ha.depth, torus_symm x y]
  refine ⟨torus_triangle _ _ _,?_⟩
  have := cycle_triangle o.1 y.1 x.1
  have := cycle_triangle o.2 y.2 x.2
  unfold torusDist
  omega

theorem axial_shift (ha : Axial a o) {x y : Torus L} {t : ℕ} (hxy : torusDist x y ≤ t) :
    a.R x ≤ a.R y + t ∧ a.R y ≤ a.R x + t ∧
    a.d x ≤ a.d y + t ∧ a.d y ≤ a.d x + t := by
  have h₁ := axial_move ha x y
  have h₂ := axial_move ha y x
  rw [torus_symm y x] at h₂
  omega

def cw (u v : Fin L) := decide (forward u v ≤ L - forward u v)

theorem cw_diff (u v w : Fin L) (h : cw u v = cw u w) {t : ℕ}
    (h₁ : cycleDist u v ≤ cycleDist u w + t) (h₂ : cycleDist u w ≤ cycleDist u v + t) :
    cycleDist v w ≤ t := by
  have huv := forward_dist u v
  have huw := forward_dist u w
  have h₃ : forward u v ≤ forward u w + t ∧ forward u w ≤ forward u v + t := by
    simp only [cw,decide_eq_decide] at h
    omega
  simp only [forward] at h₃
  simp only [cycleDist]
  split_ifs at h₃ <;> omega

def octant (o x : Torus L) :=
  (decide (cycleDist o.1 x.1 ≤ cycleDist o.2 x.2), cw o.1 x.1, cw o.2 x.2)

theorem axial_unique (ha : Axial a o) {x y : Torus L}
    (h₁ : a.d x = a.d y) (h₂ : a.R x = a.R y) (he : octant o x = octant o y) :
    x = y := by
  simp only [octant,Prod.mk.injEq,decide_eq_decide] at he
  rw [ha.depth,ha.depth] at h₁
  rw [ha.radius,ha.radius,torusDist,torusDist] at h₂
  have hi : ∀ u v w : Fin L, cycleDist u v = cycleDist u w → cw u v = cw u w → v = w := by
    intro u v w hd hc
    apply forward_inj u
    have := forward_dist u v
    have := forward_dist u w
    simp only [cw,decide_eq_decide] at hc
    omega
  exact Prod.ext (hi _ _ _ (by omega) he.2.1) (hi _ _ _ (by omega) he.2.2)

def orientAxis (o x : Torus L) :=
  if cycleDist o.1 x.1 ≤ cycleDist o.2 x.2 then (true,cw o.2 x.2)
  else (false,cw o.1 x.1)

theorem axial_cone (ha : Axial a o) {x y : Torus L} {t : ℕ}
    (hx : offset (a.R x) r ≤ t ∧ a.d x ≤ t) (hy : offset (a.R y) r ≤ t ∧ a.d y ≤ t)
    (he : orientAxis o x = orientAxis o y) : torusDist x y ≤ 2*t := by
  simp only [ha.depth,ha.radius,torusDist,offset] at hx hy
  have h₁ := cycle_triangle x.1 o.1 y.1
  have h₂ := cycle_triangle x.2 o.2 y.2
  have hs (u v : Fin L) : cycleDist u v = cycleDist v u := by simp [cycleDist,add_comm]
  rw [hs x.1 o.1] at h₁
  rw [hs x.2 o.2] at h₂
  unfold orientAxis at he
  unfold torusDist
  split_ifs at he <;> simp only [Prod.mk.injEq,true_and,Bool.true_eq_false,Bool.false_eq_true,
    false_and] at he
  · exact max_le (by omega) (cw_diff _ _ _ he (by omega) (by omega))
  · exact max_le (cw_diff _ _ _ he (by omega) (by omega)) (by omega)

theorem axial_four (ha : Axial a o) (r t : ℕ) :
    ∃ x y p q : Torus L, ∀ u, offset (a.R u) r ≤ t → a.d u ≤ t →
      u ∈ fourAt x y p q (2*t) := by
  have h (i : Bool × Bool) : ∃ x, ∀ u, offset (a.R u) r ≤ t → a.d u ≤ t →
      orientAxis o u = i → torusDist x u ≤ 2*t := by
    by_cases hi : ∃ x, (offset (a.R x) r ≤ t ∧ a.d x ≤ t) ∧ orientAxis o x = i
    · obtain ⟨x,hx,he⟩ := hi
      exact ⟨x,fun u hu hd h' => axial_cone ha hx ⟨hu,hd⟩ (he.trans h'.symm)⟩
    · exact ⟨o,fun u hu hd he => (hi ⟨u,⟨hu,hd⟩,he⟩).elim⟩
  choose p hp using h
  refine ⟨p (true,true),p (true,false),p (false,true),p (false,false),?_⟩
  intro u hu hd
  have h' := hp (orientAxis o u) u hu hd rfl
  simp only [fourAt,ballOn,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_singleton,exists_eq_left]
  rcases ho : orientAxis o u with ⟨(_|_),(_|_)⟩ <;> rw [ho] at h' <;> tauto

end TwoD.B

