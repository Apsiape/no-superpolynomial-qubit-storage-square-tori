import LaneB.CleanBand
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
set_option linter.unusedSectionVars false
open TwoD.J
variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L h r k n : ℕ} {e : Sites (Torus L)} {a : Axes (Torus L)} {o : Torus L}
  {H : ℝ}

variable {Z : Finset (Torus L)} {v : TwoD.J.Visible} {m : BandModel e Z v}

theorem permuted_norm (f : κ ≃ ι) (X : Op ι) : ‖X.submatrix f f‖ ≤ ‖X‖ := by
  apply gram_compress f f.injective
  exact (Matrix.submatrix_mul_equiv Xᴴ X f f f).symm

theorem full_contract (m : BandModel e Z v) (D : VisibleOp v) : ‖fullWeight m D‖ ≤ ‖D‖ :=
  (permuted_norm _ _).trans ((permuted_norm _ _).trans (lift_norm _))

theorem permuted_one (f : κ ≃ ι) : (1 : Op ι).submatrix f f = 1 := by
  ext x y
  simp [Matrix.one_apply,f.injective.eq_iff]

theorem full_identity (m : BandModel e Z v) : fullWeight m 1 = 1 := by
  rw [fullWeight,fitMatrix,thicken,lift_one,permuted_one,permuted_one]

theorem full_inverse (m : BandModel e Z v) {D : VisibleOp v} (hu : IsUnit D) :
    (fullWeight m D)⁻¹ = fullWeight m D⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [← full_weight_mul,inv_l hu,full_identity]

theorem external_back (τ : Type) [Fintype τ] [DecidableEq τ] [Nonempty τ] (X : Op ι) :
    ‖X‖ ≤ ‖external τ X‖ := by
  obtain ⟨t⟩ := ‹Nonempty τ›
  apply gram_compress (fun i => (t,i)) (fun _ _ ht => congrArg Prod.snd ht)
  rw [← external_adj,← external_mul]
  ext i j
  change (1 : Op τ) t t * (Xᴴ*X) i j = _
  rw [Matrix.one_apply_eq,one_mul]

theorem padded_grams (hf : BandForm a o h r k H m) :
    liftR (Fin v.y) (external (Fin v.j) (zGram (bandY m))) = fullWeight m (fillExit v (Dr m)) := by
  rw [← padded_trace hf,paddedTrace,zGram,zGram,external_mul,external_adj,lift_mul,lift_adj]

theorem trace_condition (hf : BandForm a o h r k H m) (hs : scaleClean m) :
    ‖zGram (bandY m)‖ ≤ 1 ∧ ‖(zGram (bandY m))⁻¹‖ ≤ Real.exp (H*(h:ℝ)^2) := by
  let _ : Nonempty (Fin v.j) := ⟨⟨0,hf.inhabited.1⟩⟩
  let _ : Nonempty (Fin v.y) := ⟨⟨0,hf.inhabited.2.2⟩⟩
  have h (X : Alg e) := (external_back (Fin v.j) X).trans (lift_back (Fin v.y) _)
  have he := hf.condition
  rw [hs.2,one_mul] at he
  constructor
  · apply (h _).trans
    rw [padded_grams hf]
    exact (full_contract m _).trans_eq hs.2
  · apply (h _).trans
    rw [external_inv,lift_inv,padded_grams hf,full_inverse m
      (hf.faithful _ (Or.inr (Or.inr (Or.inr rfl)))).isUnit]
    exact (full_contract m _).trans he

end TwoD.B

