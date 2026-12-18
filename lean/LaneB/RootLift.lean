import LaneB.TrialCorrect
import LaneB.Quad
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

variable {τ : Type} [Fintype τ] [DecidableEq τ]

theorem root_lift (κ : Type) [Fintype κ] [DecidableEq κ] {X : Op ι} (hx : 0 ≤ X) :
    CFC.sqrt (liftR κ X) = liftR κ (CFC.sqrt X) := by
  have h {Y : Op ι} (hy : 0 ≤ Y) : 0 ≤ liftR κ Y :=
    (hy.posSemidef.kronecker (PosSemidef.one (n := κ))).nonneg
  rw [CFC.sqrt_eq_iff _ _ (h hx) (h (CFC.sqrt_nonneg X)),
    ← lift_mul,CFC.sqrt_mul_sqrt_self _ hx]

theorem root_surround (τ : Type) [Fintype τ] [DecidableEq τ] {X : Op (ι × κ)} (hx : 0 ≤ X) :
    CFC.sqrt (surround τ X) = surround τ (CFC.sqrt X) := by
  have h {Y : Op (ι × κ)} (hy : 0 ≤ Y) : 0 ≤ surround τ Y :=
    ((PosSemidef.one (n := τ)).kronecker hy.posSemidef |>.submatrix
      (Equiv.prodAssoc τ ι κ)).nonneg
  rw [CFC.sqrt_eq_iff _ _ (h hx) (h (CFC.sqrt_nonneg _)),
    ← surround_mul,CFC.sqrt_mul_sqrt_self _ hx]

theorem pos_commute {A B : Op ι} (ha : A.PosDef) (hb : B.PosDef)
    (hc : (A*B).PosDef) : Commute A B := by
  have h := hc.isHermitian.eq
  rw [conjTranspose_mul, ha.isHermitian.eq, hb.isHermitian.eq] at h
  exact h.symm

theorem commute_roots {A B : Op ι} (h : Commute A B) :
    Commute (CFC.sqrt A) (CFC.sqrt B) :=
  (h.cfcₙ_nnreal NNReal.sqrt).symm.cfcₙ_nnreal NNReal.sqrt |>.symm

theorem lift_pd_back [Nonempty κ] {A : Op ι} (h : (liftR κ A).PosDef) : A.PosDef := by
  obtain ⟨k⟩ := ‹Nonempty κ›
  have hh := h.submatrix (e := fun i => (i,k)) (fun _ _ ht => congrArg Prod.fst ht)
  have he : (liftR κ A).submatrix (fun i => (i,k)) (fun i => (i,k)) = A := by
    ext
    simp [liftR]
  rwa [he] at hh

theorem surround_pd_back [Nonempty τ] {A : Op (ι × κ)} (h : (surround τ A).PosDef) :
    A.PosDef := by
  obtain ⟨i⟩ := ‹Nonempty τ›
  let f : ι × κ → (τ × ι) × κ := fun x => ((i,x.1),x.2)
  have hf : Function.Injective f := by rintro ⟨a,b⟩ ⟨c,d⟩; simp [f]
  have hh := h.submatrix hf
  have he : (surround τ A).submatrix f f = A := by
    ext ⟨a,b⟩ ⟨c,d⟩
    change (1 : Op τ) i i * A (a,b) (c,d) = _
    rw [Matrix.one_apply_eq,one_mul]
  rwa [he] at hh

theorem root_external (τ : Type) [Fintype τ] [DecidableEq τ] {X : Op ι} (hx : 0 ≤ X) :
    CFC.sqrt (external τ X) = external τ (CFC.sqrt X) := by
  have h {Y : Op ι} (hy : 0 ≤ Y) : 0 ≤ external τ Y :=
    ((PosSemidef.one (n := τ)).kronecker hy.posSemidef).nonneg
  rw [CFC.sqrt_eq_iff _ _ (h hx) (h (CFC.sqrt_nonneg X)),
    ← external_mul,CFC.sqrt_mul_sqrt_self _ hx]

theorem trace_commute {X : Op ι} {A : Op (ι × κ)} (h : Commute (liftR κ X) A) :
    Commute X (trOut A) := by
  have he := congrArg trOut h.eq
  rw [liftR,trOut_left,trOut_right] at he
  exact he

theorem root_sandwich {X Y : Op ι} (hx : 0 ≤ X) (hy : 0 ≤ Y) (h : Commute X Y) :
    zGram (CFC.sqrt Y * CFC.sqrt X) = X*Y := by
  have hu : Commute (CFC.sqrt Y) X := h.symm.cfcₙ_nnreal NNReal.sqrt
  rw [zGram,conjTranspose_mul,mul_assoc,← mul_assoc (CFC.sqrt X),sqrt_gram _ hx,
    ← mul_assoc,hu.eq,mul_assoc,sqrt_gram _ hy]


end TwoD.B
