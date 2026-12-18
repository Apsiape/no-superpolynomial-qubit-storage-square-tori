import Foundation
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.A
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

def channelMap (E : Channel ι κ) : Op ι →ₗ[ℂ] Op κ where
  toFun := E.act
  map_add' := by intros; simp [Channel.act, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' := by intros; simp [Channel.act, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

theorem channel_for {τ : Type} [Fintype τ] (K : τ → Matrix κ ι ℂ)
    (h : ∀ X : Op ι, trace (∑ i, K i * X * (K i)ᴴ) = trace X) :
    ∃ R : Channel ι κ, ∀ X, R.act X = ∑ i, K i * X * (K i)ᴴ := by
  let e := (Fintype.equivFin τ).symm
  refine ⟨⟨_, fun i => K (e i), ?_⟩, fun X => e.sum_comp (fun i => K i * X * (K i)ᴴ)⟩
  rw [e.sum_comp (fun i => (K i)ᴴ * K i)]
  have hh (T : Op ι) : trace ((∑ i, (K i)ᴴ * K i) * T) = trace T := by
    simpa only [Matrix.sum_mul, trace_sum, trace_mul_cycle (K _) T] using h T
  ext a b
  have he := hh (single b a 1)
  rw [trace_mul_single, ← Matrix.one_mul (single b a 1), trace_mul_single] at he
  simpa using he

/-- A positive matrix of matrix-unit images suffices. Reference indices are last. -/
theorem of_choi (T : Op ι →ₗ[ℂ] Op κ)
    (hp : (Matrix.of fun i j : κ × ι => T (single i.2 j.2 1) i.1 j.1).PosSemidef)
    (ht : ∀ X, trace (T X) = trace X) : ∃ E : Channel ι κ, E.act = T := by
  obtain ⟨W,hW⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
  let K (i : κ × ι) : Matrix κ ι ℂ := .of fun d a => star (W i (d,a))
  have hm (a b : ι) : T (single a b 1) = ∑ i, K i * single a b (1:ℂ) * (K i)ᴴ := by
    ext d e
    have he := congrArg (fun X : Op (κ × ι) => X (d,a) (e,b)) hW
    simpa [K, star_eq_conjTranspose, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
      single_apply, ite_and] using he
  have hall (X : Op ι) : T X = ∑ i, K i * X * (K i)ᴴ := by
    have he : X = ∑ a, ∑ b, X a b • single a b (1:ℂ) := by
      ext; simp [Matrix.sum_apply,single_apply,ite_and]
    rw [he]
    simp only [map_sum, map_smul, hm, Finset.smul_sum, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    rw [Finset.sum_comm (γ := κ × ι)]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  obtain ⟨E,hE⟩ := channel_for K (fun X => by rw [← hall,ht])
  exact ⟨E,funext fun X => (hE X).trans (hall X).symm⟩

def block {τ : Type} (X : Op (ι × τ)) (a b : τ) : Op ι :=
  Matrix.of fun i j => X (i,a) (j,b)

def amplify {τ : Type} (T : Op ι → Op κ) (X : Op (ι × τ)) : Op (κ × τ) :=
  Matrix.of fun i j => T (block X i.2 j.2) i.1 j.1

theorem kraus (T : Op ι →ₗ[ℂ] Op κ)
    (cp : ∀ (r : ℕ) (X : Op (ι × Fin r)), X.PosSemidef → (amplify T X).PosSemidef)
    (ht : ∀ X, trace (T X) = trace X) : ∃ E : Channel ι κ, E.act = T := by
  let e := Fintype.equivFin ι
  let v : ι × Fin (Fintype.card ι) → ℂ := fun i => if i.1 = e.symm i.2 then 1 else 0
  have hp := (cp _ _ (posSemidef_vecMulVec_self_star v)).submatrix
    (fun i : κ × ι => (i.1,e i.2))
  have hb (a b : ι) : block (vecMulVec v (star v)) (e a) (e b) = single a b 1 := by
    ext i j
    simp [block,v,vecMulVec_apply,single_apply,ite_and]
    split_ifs <;> simp_all
  apply of_choi T _ ht
  simpa only [submatrix, amplify, of_apply, hb] using hp

theorem channel_comp {τ : Type} [Fintype τ] (E : Channel ι κ) (R : Channel κ τ) :
    ∃ Q : Channel ι τ, Q.act = R.act ∘ E.act := by
  let K (i : Fin R.count × Fin E.count) := R.K i.1 * E.K i.2
  have hh (X : Op ι) : R.act (E.act X) = ∑ i, K i * X * (K i)ᴴ := by
    simp only [Channel.act, Fintype.sum_prod_type, K, Matrix.mul_sum, Matrix.sum_mul,
      conjTranspose_mul, Matrix.mul_assoc]
  obtain ⟨Q,hQ⟩ := channel_for K (fun X => by rw [← hh,channel_tp,channel_tp])
  exact ⟨Q,funext fun X => (hQ X).trans (hh X).symm⟩

end TwoD.A

