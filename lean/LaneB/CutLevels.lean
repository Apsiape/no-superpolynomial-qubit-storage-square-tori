import LaneB.Axial
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
set_option linter.unusedSectionVars false
open TwoD.J
variable {S : Type} [Fintype S] [DecidableEq S]
variable {L h r k n : ℕ} {e : Sites (Torus L)} {a : Axes (Torus L)} {o : Torus L}
  {H : ℝ}


def highEdge (a : Axes S) (r k : ℕ) (x : S) := 300*r + (100*k + a.d x) < 300*a.R x

def lowEdge (a : Axes S) (r k : ℕ) (x : S) := 300*r < 300*a.R x + (100*k + a.d x)

def cutLevel (a : Axes S) (r k : ℕ) (lo : Bool) (x : S) :=
  if lo then lowEdge a r k x else highEdge a r k x

def radialGap (a : Axes S) (r k : ℕ) (lo : Bool) (x : S) :=
  if lo then offset (300*r) (300*a.R x + (100*k+a.d x))
  else offset (300*r + (100*k+a.d x)) (300*a.R x)

def crossingRow (a : Axes S) (r k : ℕ) (lo : Bool) (m t : ℕ) :=
  Finset.univ.filter (fun x => a.d x = m ∧ radialGap a r k lo x ≤ t)

theorem crossing_card (ha : Axial a o) (r k : ℕ) (lo : Bool) (m t : ℕ) :
    (crossingRow a r k lo m t).card ≤ (t+1)*16 := by
  let s := crossingRow a r k lo m t
  let f : s → Fin (t+1) × Bool × Bool × Bool × Bool :=
    fun x => (⟨radialGap a r k lo x, Nat.lt_succ_of_le (Finset.mem_filter.mp x.property).2.2⟩,
      decide (cutLevel a r k lo x), octant o x)
  have hinj : Function.Injective f := by
    intro x y he
    have hx := (Finset.mem_filter.mp x.property).2.1
    have hy := (Finset.mem_filter.mp y.property).2.1
    have hd := hx.trans hy.symm
    have hg := congrArg (fun u : Fin (t+1) × Bool × Bool × Bool × Bool => u.1.val) he
    have hc := congrArg (fun u : Fin (t+1) × Bool × Bool × Bool × Bool => u.2.1) he
    apply Subtype.ext
    apply axial_unique ha hd _ (congrArg (fun u => u.2.2) he)
    change radialGap a r k lo x.val = radialGap a r k lo y.val at hg
    change decide (cutLevel a r k lo x.val) = decide (cutLevel a r k lo y.val) at hc
    cases lo <;> simp only [radialGap,offset,cutLevel,ite_true,Bool.false_eq_true,ite_false,
      decide_eq_decide,highEdge,lowEdge] at hg hc <;> omega
  simpa [s,Fintype.card_prod] using Fintype.card_le_of_injective f hinj

theorem crossing_sum (ha : Axial a o) (r k : ℕ) (lo : Bool) :
    (∑ x, Real.exp (-1*(a.d x:ℝ)) * Real.exp (-1*(radialGap a r k lo x:ℝ))) ≤ 64 := by
  have hb : BinBound a.d (fun x => Real.exp (-1*(radialGap a r k lo x:ℝ))) 32 := by
    intro m
    have h' : BinBound (radialGap a r k lo) (fun x => if a.d x = m then 1 else 0) 16 := by
      intro t
      let s := Finset.univ.filter fun x => radialGap a r k lo x = t ∧ a.d x = m
      let f : s → Bool × Bool × Bool × Bool :=
        fun x => (decide (cutLevel a r k lo x),octant o x)
      have hf : Function.Injective f := by
        intro x y he
        have hx := (Finset.mem_filter.mp x.property).2
        have hy := (Finset.mem_filter.mp y.property).2
        have hg := hx.1.trans hy.1.symm
        have hd := hx.2.trans hy.2.symm
        have hc : decide (cutLevel a r k lo x.val) = decide (cutLevel a r k lo y.val) :=
          congrArg Prod.fst he
        apply Subtype.ext
        apply axial_unique ha hd _ (congrArg Prod.snd he)
        cases lo <;> simp only [radialGap,offset,cutLevel,ite_true,Bool.false_eq_true,ite_false,
          decide_eq_decide,highEdge,lowEdge] at hg hc <;> omega
      have he : s.card ≤ 16 := by simpa [Fintype.card_prod] using Fintype.card_le_of_injective f hf
      rw [← Finset.sum_filter,← Finset.sum_filter,Finset.filter_filter,Finset.sum_const,
        nsmul_eq_mul,mul_one]
      exact_mod_cast he
    have ht := bin_sum (by norm_num) h' (fun i => Real.exp (-1*(i:ℝ)))
      (fun _ => (Real.exp_pos _).le) (exp_tail_sum (q := 1) le_rfl)
    norm_num [mul_ite] at ht
    simpa using ht
  exact (bin_sum (by norm_num) hb _ (fun _ => (Real.exp_pos _).le)
    (exp_tail_sum (q := 1) le_rfl)).trans_eq (by norm_num)

theorem collar_high {x : Torus L} (hx : x ∈ sideCollar a r k false) :
    highEdge a r k x ∧ 100*k+a.d x ≤ radialGap a r k false x ∧
    radialGap a r k false x ≤ 3*(100*k+a.d x) ∧ offset (a.R x) r ≤ 2*(k+a.d x) := by
  have h := (Finset.mem_filter.mp hx).2
  simp only [Bool.false_eq_true,ite_false,highEdge,radialGap,offset] at h ⊢
  omega

theorem collar_low {x : Torus L} (hx : x ∈ sideCollar a r k true) :
    ¬lowEdge a r k x ∧ 100*k+a.d x ≤ radialGap a r k true x := by
  have h := (Finset.mem_filter.mp hx).2
  simp only [ite_true,lowEdge,radialGap,offset] at h ⊢
  omega

theorem edge_inclusion {x : Torus L} (hx : highEdge a r k x) : lowEdge a r k x := by
  unfold highEdge at hx
  unfold lowEdge
  omega

def cutZone (a : Axes S) (r k : ℕ) (lo : Bool) :=
  Finset.univ.filter fun x => (lo = false → lowEdge a r k x) ∧ x ∉ sideCollar a r k false ∧
    x ∉ sideCollar a r k true

theorem buffer_of_gap {x : Torus L} {lo : Bool} (hk : 0 < k)
    (hx : radialGap a r k lo x ≤ 2*(k+a.d x)/3) :
    x ∉ sideCollar a r k false ∧ x ∉ sideCollar a r k true ∧
    (lo = false → lowEdge a r k x) := by
  have hu := fun h : x ∈ sideCollar a r k false => collar_high h
  have hv := fun h : x ∈ sideCollar a r k true => collar_low h
  cases lo <;> simp only [radialGap,ite_true,Bool.false_eq_true,ite_false,offset,highEdge,
    lowEdge] at hx hu hv ⊢ <;> refine ⟨fun h => ?_,fun h => ?_,?_⟩ <;>
    first | (specialize hu h; omega) | (specialize hv h; omega) | omega | simp

end TwoD.B

