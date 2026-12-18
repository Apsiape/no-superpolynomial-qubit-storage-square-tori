import LaneB.CoastBasis
import LaneB.RimEcho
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
def Factors (w : Finset S) (q : Config d ≃ (ι × κ)) :=
  ∀ X, Supported d w X ↔ ∃ A, lay q A = X

theorem finite_factors (d : Sites S) (w : Finset S) :
    ∃ (i j : ℕ) (q : Config d ≃ (Fin i × Fin j)), Nonempty (Fin j) ∧ Factors w q := by
  let a := Fintype.equivFin (Piece d w)
  let b := Fintype.equivFin (Piece d wᶜ)
  let q := (separate d w).trans (Equiv.prodCongr a b)
  have he (A) : lay q A = embed d w (inBasis a A) := by
    rw [separate_embed]
    ext x y
    simp [lay,inBasis,q,liftR,Matrix.one_apply]
  refine ⟨_,_,q,⟨b (fun x => ⟨0,d.pos _⟩)⟩,fun X => ⟨?_,?_⟩⟩
  · rintro ⟨T,rfl⟩
    exact ⟨inBasis a.symm T,by rw [he,inBasis_back]⟩
  · rintro ⟨T,rfl⟩
    exact ⟨_,he _⟩

theorem Factors.supp {w : Finset S} {q : Config d ≃ (ι × κ)} (h : Factors w q)
    (A : Op ι) : Supported d w (lay q A) := (h _).mpr ⟨_,rfl⟩

theorem basis_unit_back (q : ι ≃ κ) {X : Op κ} (h : IsUnit (inBasis q X)) : IsUnit X := by
  simpa only [basis_back_symm] using basis_unit q.symm h

theorem lay_unit_back [Nonempty κ] (q : τ ≃ (ι × κ)) {X : Op ι} (h : IsUnit (lay q X)) :
    IsUnit X := by
  have ht := inv_r (basis_unit_back q h)
  rw [← lift_inv,← lift_mul,← lift_one (κ := κ) (ι := ι)] at ht
  exact IsUnit.of_mul_eq_one X⁻¹ (lay_inj q (congrArg (inBasis q) ht))

theorem lay_adjoint_comm {q : τ ≃ (ι × κ)} {A : Op ι} {W : Op (ι × κ)}
    (h : Commute (lay q A) (inBasis q W)) :
    Commute (liftR κ A) W := (basis_comm q).mp h

variable [Nonempty κ] {q : Config e ≃ (ι × κ)} {b : CoastParams}

def LocEcho (q : Config e ≃ (ι × κ)) (A B : Op ι) (w : Finset (Torus L)) (b : CoastParams)
    (k : ℕ) :=
  ∀ t : ℝ, |t| ≤ b.time k → ∃ U ∈ unitary (Op ι), Supported e w (lay q U) ∧
    ‖echo A B t-U‖ ≤ b.localError k * |t|

theorem loc_echo (hf : b.valid F) (hs : s.Nonempty) (hk : ⌈b.range⌉₊ ≤ k)
    (p : CoastLine s b.span ⌈b.range⌉₊ k) (hb : b.load k*b.time k ≤ 1)
    {w : Finset (Torus L)} (hq : Factors w q) (hw : p.belt ⊆ w)
    {A B : Op ι} (ha : lay q A = energy F) (hd : lay q B = energy (parted F p.inside)) :
    LocEcho q A B p.belt b k := by
  intro t ht
  obtain ⟨U,hu,hsu,he⟩ := rim_echo hf hs hk p hb ht
  obtain ⟨D,rfl⟩ := (hq U).mp (supported_mono hw hsu)
  refine ⟨D,lay_unitary q hu,hsu,?_⟩
  rw [← lay_norm q,show lay q (echo A B t-D) = lay q (echo A B t) - lay q D by
    rw [lay,lift_sub]; rfl,lay_echo,ha,hd]
  exact he

theorem LocEcho.reverse {A B : Op ι} {w : Finset (Torus L)}
    (h : LocEcho q A B w b k) (ha : A.IsHermitian) (hb : B.IsHermitian) :
    LocEcho q B A w b k := by
  intro t ht
  obtain ⟨U,hu,hs,he⟩ := h t ht
  refine ⟨Uᴴ,⟨?_,?_⟩,by rw [lay_adj]; exact supported_adjoint hs,?_⟩
  · simpa only [Matrix.star_eq_conjTranspose,conjTranspose_conjTranspose] using hu.2
  · simpa only [Matrix.star_eq_conjTranspose,conjTranspose_conjTranspose] using hu.1
  rw [← echo_adj ha hb,← conjTranspose_sub,Matrix.l2_opNorm_conjTranspose]
  exact he

end TwoD.B

