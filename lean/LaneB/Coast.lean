import LaneB.CutRows
import LaneB.Scan
import LaneB.Islands
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
set_option linter.unusedSectionVars false
open TwoD.J
variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

variable {L h k n m d₀ z : ℕ} {e : Sites (Torus L)} {s : Finset (Torus L)}
  {r J β : ℝ} {F : Interaction e}
def rim (s : Finset (Torus L)) (p w : ℕ) :=
  Finset.univ.filter fun x => offset (distanceTo s x) p ≤ w

theorem in_rim {x : Torus L} {p w : ℕ} :
    x ∈ rim s p w ↔ offset (distanceTo s x) p ≤ w := by simp [rim]

theorem expand_rim (s : Finset (Torus L)) (p k : ℕ) :
    ballOn (rim s p k) k ⊆ rim s p (2*k) := by
  intro x hx
  obtain ⟨y,hy,h⟩ := (Finset.mem_filter.mp hx).2
  rw [in_rim] at hy ⊢
  have h₁ := dist_lipschitz s x y
  have h₂ := dist_lipschitz s y x
  rw [torus_symm x y] at h₂
  unfold offset at *
  omega

def coastSide (m : ℕ) := 2*((m+5)*11)+1

def coastArea (m k : ℕ) := (coastSide m*k)^2

theorem island_box (hi : Island h m s) :
    ∃ x : Torus L, ∀ y ∈ ballOn s (5*h), torusDist x y ≤ (m+5)*h := by
  obtain ⟨x,hx⟩ := hi.1
  refine ⟨x,fun y hy => ?_⟩
  obtain ⟨u,hu,huy⟩ := (Finset.mem_filter.mp hy).2
  rw [add_mul]
  exact (torus_triangle x u y).trans (Nat.add_le_add (hx _ hu) huy)

theorem coast_area (hi : Island h m s) (hh : h ≤ 11*k) (hk : 0 < k) :
    (ballOn s (5*h)).card ≤ coastArea m k := by
  obtain ⟨o,hd⟩ := island_box hi
  let R := (m+5)*h
  let u (x : ballOn s (5*h)) := (arc R o.1 x.val.1,arc R o.2 x.val.2)
  let p (x : ballOn s (5*h)) : Fin (2*R+1) × Fin (2*R+1) :=
    (⟨(u x).1,arc_le _ _ (le_trans (le_max_left _ _) (hd _ x.property))⟩,
      ⟨(u x).2,arc_le _ _ (le_trans (le_max_right _ _) (hd _ x.property))⟩)
  have hp : Function.Injective p := by
    intro x y he
    apply Subtype.ext
    exact Prod.ext (arc_inj _ _ (congrArg (fun z => z.1.val) he))
      (arc_inj _ _ (congrArg (fun z => z.2.val) he))
  have h₁ : (ballOn s (5*h)).card ≤ (2*R+1)^2 := by
    simpa [pow_two] using Fintype.card_le_of_injective p hp
  apply h₁.trans
  apply Nat.pow_le_pow_left
  unfold coastSide R
  rw [add_mul _ 1,one_mul,mul_assoc,mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hh)) hk

theorem coast_origin (x : Fin L) (w : ℕ) (hw : 2*w+1 ≤ L) :
    ∃ u : Fin L, forward u x = w := by
  by_cases hx : w ≤ x.val
  · refine ⟨⟨x.val-w,by omega⟩,?_⟩
    simp only [forward]
    split <;> omega
  · refine ⟨⟨L+x.val-w,by omega⟩,?_⟩
    simp only [forward]
    split <;> omega

def coastFit (m : ℕ) := 2*(m+5)+1

theorem coast_cover (hi : Island h m s) (hp : 0 < h)
    (hl : coastFit m*h ≤ L) :
    ∃ o : Torus L, ballOn s (5*h) ⊆ sq o (coastFit m*h) := by
  obtain ⟨x,hx⟩ := island_box hi
  let w := (m+5)*h
  have hw : 2*w+1 ≤ coastFit m*h := by
    unfold coastFit w
    rw [add_mul _ 1,one_mul,mul_assoc]
    omega
  obtain ⟨u,hu⟩ := coast_origin x.1 w (hw.trans hl)
  obtain ⟨v,hv⟩ := coast_origin x.2 w (hw.trans hl)
  refine ⟨(u,v),fun y hy => in_sq.mpr ?_⟩
  have h₁ := (forward_near (le_trans (le_max_left _ _) (hx _ hy)) hu.ge
    (by change forward u x.1 + w < L; omega)).1
  have h₂ := (forward_near (le_trans (le_max_right _ _) (hx _ hy)) hv.ge
    (by change forward v x.2 + w < L; omega)).1
  change forward u y.1 < _ ∧ forward v y.2 < _
  change forward u y.1 ≤ forward u x.1+w at h₁
  change forward v y.2 ≤ forward v x.2+w at h₂
  omega

end TwoD.B

