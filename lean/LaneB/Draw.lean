import LaneB.Quad
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}

def otherRoute (b : Bool) (s : Finset (Torus L)) (x : Torus L) : Slots L :=
  (!(route b s x).1,x)

theorem either_route (b : Bool) (s : Finset (Torus L)) (p : Slots L) :
    p = route b s p.2 ∨ p = otherRoute b s p.2 := by
  rcases p with ⟨v,x⟩
  simp only [otherRoute,route,Prod.mk.injEq,and_true]
  cases v <;> cases b <;> by_cases hx : x ∈ s <;> simp [hx]

def splitCfg (e : Sites (Torus L)) (b : Bool) (s : Finset (Torus L)) :
    Config (doubled e) ≃ Config e × Config e where
  toFun i := (fun x => i (route b s x),fun x => i (otherRoute b s x))
  invFun k := fun p => if p = route b s p.2 then k.1 p.2 else k.2 p.2
  left_inv i := by
    funext p
    change (if p = route b s p.2 then i (route b s p.2) else i (otherRoute b s p.2)) = i p
    rcases either_route b s p with h|h
    · apply (if_pos h).trans
      exact congrArg (β := Local e p.2) (fun y : Bool => (i (y,p.2) : Local e p.2)) (congrArg Prod.fst h.symm)
    · have he : p ≠ route b s p.2 := by
        intro h'
        have hu := congrArg Prod.fst (h'.symm.trans h)
        change (route b s p.2).1 = !(route b s p.2).1 at hu
        cases hv : (route b s p.2).1 <;> simp [hv] at hu
      apply (if_neg he).trans
      exact congrArg (β := Local e p.2) (fun y : Bool => (i (y,p.2) : Local e p.2)) (congrArg Prod.fst h.symm)
  right_inv k := by
    apply Prod.ext <;> funext x
    · exact if_pos rfl
    · exact if_neg (by cases b <;> by_cases hx : x ∈ s <;> simp [otherRoute,route,hx])

theorem drawn_mat (b : Bool) (s : Finset (Torus L)) (T : Alg e) :
    drawn e b s T = (liftR (Config e) T).submatrix (splitCfg e b s) (splitCfg e b s) := by
  ext i j
  simp only [drawn,of_apply,submatrix_apply,liftR,kroneckerMap_apply,Matrix.one_apply,splitCfg,
    Equiv.coe_fn_mk,otherRoute]
  by_cases h : ∀ x, i (!(route b s x).1,x) = j (!(route b s x).1,x)
  · rw [if_pos h]
    split
    · rw [mul_one]
    · next g => exact (g (funext h)).elim
  · rw [if_neg h]
    split
    · next g => exact (h (congrFun g)).elim
    · rw [mul_zero]

theorem drawn_mul (b : Bool) (s : Finset (Torus L)) (T U : Alg e) :
    drawn e b s (T*U) = drawn e b s T * drawn e b s U := by
  rw [drawn_mat,drawn_mat,drawn_mat,lift_mul,submatrix_mul_equiv]

theorem drawn_adj (b : Bool) (s : Finset (Torus L)) (T : Alg e) :
    drawn e b s Tᴴ = (drawn e b s T)ᴴ := by rw [drawn_mat,drawn_mat,lift_adj];rfl

theorem drawn_trace (b : Bool) (s : Finset (Torus L)) (T : Alg e) :
    trace (drawn e b s T) = trace T * (Fintype.card (Config e) : ℂ) := by
  rw [drawn_mat,Matrix.trace]
  change (∑ i, liftR (Config e) T (splitCfg e b s i) (splitCfg e b s i)) = _
  rw [Equiv.sum_comp (splitCfg e b s) (fun i => liftR (Config e) T i i)]
  change trace (liftR (Config e) T) = _
  rw [liftR,trace_kronecker,trace_one]

def padded (b : Bool) (s : Finset (Torus L)) (A : Alg e) :=
  (Fintype.card (Config e) : ℝ)⁻¹ • drawn e b s A

theorem quad_padded (b : Bool) (s : Finset (Torus L)) (A T : Alg e) :
    quad (padded b s A) (drawn e b s T) = quad A T := by
  let _ := config_ne e
  have hp : 0 < (Fintype.card (Config e) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [padded,quad_scale,quad,← drawn_adj,← drawn_mul,← drawn_mul,drawn_trace,quad]
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,mul_zero,sub_zero]
  field_simp


end TwoD.B
