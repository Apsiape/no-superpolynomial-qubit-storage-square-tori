import LaneB.FinishFlags
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}

def install (e : Sites (Torus L)) (b : Bool) (s : Finset (Torus L)) :
    Alg e →⋆ₐ[ℂ] Alg (doubled e) where
  toFun := drawn e b s
  map_one' := by
    rw [drawn_mat,lift_one]
    ext i j
    simp [submatrix_apply,Matrix.one_apply]
  map_zero' := by
    ext i j
    simp [drawn]; intros; rfl
  map_mul' := drawn_mul b s
  map_add' := by
    intro X Y
    ext i j
    simp only [drawn,of_apply,Matrix.add_apply]
    split
    · rfl
    · simp
  commutes' := by
    intro c
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    have he : drawn e b s 1 = 1 := by
      rw [drawn_mat,lift_one]
      ext i j
      simp [submatrix_apply,Matrix.one_apply]
    rw [← he]
    ext i j
    simp only [drawn,of_apply,Matrix.smul_apply]
    split
    · rfl
    · simp
  map_star' := drawn_adj b s

theorem install_apply (b : Bool) (s : Finset (Torus L)) (T : Alg e) :
    install e b s T = drawn e b s T := rfl

theorem drawn_scale (b : Bool) (s : Finset (Torus L)) (a : ℝ) (T : Alg e) :
    drawn e b s (a • T) = a • drawn e b s T := by
  ext i j
  simp only [drawn,of_apply,Matrix.smul_apply]
  split
  · rfl
  · simp

theorem padded_scale (b : Bool) (s : Finset (Torus L)) (a : ℝ) (T : Alg e) :
    padded b s (a • T) = a • padded b s T := by rw [padded,drawn_scale,padded,smul_comm]

def toggle (b : Bool) (s : Finset (Torus L)) (q : Slots L) : Slots L :=
  (if b ∧ q.2 ∈ s then !q.1 else q.1,q.2)

theorem toggle_sq (b : Bool) (s : Finset (Torus L)) (q : Slots L) :
    toggle b s (toggle b s q) = q := by
  rcases q with ⟨c,x⟩
  by_cases hx : x ∈ s <;> cases b <;> simp [toggle,hx]

def toggleCfg (e : Sites (Torus L)) (b : Bool) (s : Finset (Torus L)) :
    Config (doubled e) ≃ Config (doubled e) where
  toFun i := fun q => i (toggle b s q)
  invFun i := fun q => i (toggle b s q)
  left_inv i := by
    funext q
    exact eq_of_heq (value_heq i (toggle_sq b s q))
  right_inv i := by
    funext q
    exact eq_of_heq (value_heq i (toggle_sq b s q))

def reroute (b : Bool) (s : Finset (Torus L)) (T : Alg (doubled e)) :=
  T.submatrix (toggleCfg e b s) (toggleCfg e b s)

theorem reroute_mul (b : Bool) (s : Finset (Torus L)) (T U : Alg (doubled e)) :
    reroute b s (T*U) = reroute b s T * reroute b s U :=
  (Matrix.submatrix_mul_equiv T U (toggleCfg e b s) (toggleCfg e b s) (toggleCfg e b s)).symm

theorem reroute_adj (b : Bool) (s : Finset (Torus L)) (T : Alg (doubled e)) :
    reroute b s Tᴴ = (reroute b s T)ᴴ := rfl

theorem reroute_trace (b : Bool) (s : Finset (Torus L)) (T : Alg (doubled e)) :
    trace (reroute b s T) = trace T := Equiv.sum_comp (toggleCfg e b s) (fun i => T i i)


end TwoD.B
