import LaneB.CoastEnds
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
variable {b : CoastParams} {p : Coast s b.span ⌈b.range⌉₊ h k}
  {q : Config e ≃ (ι × κ)} {P Y : Op ι} {W : Op (ι × κ)}
theorem supp_boltz {u : Finset S} {A : Alg d} (h : Supported d u A) (t : ℝ) :
    Supported d u (boltz t A) :=
  support_iff_miss.mpr fun x hx i j => ((support_iff_miss.mp h x hx i j).smul_left (-t)).exp_left

theorem basis_gram (q : ι ≃ κ) (D : Op κ) : inBasis q (zGram D) = zGram (inBasis q D) := by
  rw [zGram,inBasis_mul,inBasis_adj,zGram]

theorem root_gram {D : Op ι} (h : IsUnit D) : zGram (zRoot D) = zGram D := by
  rw [zGram,(zRoot_pd _).isHermitian.eq,zRoot_sq h]

theorem basis_root_read (q : ι ≃ κ) {A : Op ι} (ha : IsUnit A) :
    zGram (inBasis q (zRoot (inBasis q.symm A))) = zGram A := by
  rw [← basis_gram,root_gram (basis_unit _ ha),basis_gram,inBasis_back]

theorem end_pair (q : Config e ≃ (ι × κ)) (hq : Factors p.right.insideᶜ q) [Nonempty κ]
    {E T L R : Alg e} (he : IsUnit E) (ht : IsUnit T)
    (hs : Supported e p.left.insideᶜ E) (hu : Supported e p.right.inside T)
    (hl : Retained b k p.left.belt L) (hr : Retained b k p.right.belt R) :
    ∃ P W, CoastEnds b p q P W ∧ lay q P = E*L ∧
      inBasis q (zGram W) = zGram (T*R) := by
  have hP : Supported e p.front (E*L) := support_pair
    (supported_mono Finset.subset_union_right hs) (supported_mono Finset.subset_union_left hl.supp)
  have hR : Supported e p.back (T*R) := support_pair
    (supported_mono Finset.subset_union_right hu) (supported_mono Finset.subset_union_left hr.supp)
  have hsub : p.front ⊆ p.right.insideᶜ :=
    fun x h => Finset.mem_compl.mpr fun hx =>
      Finset.disjoint_left.mp p.gaps.clear h (Finset.mem_union_right _ hx)
  obtain ⟨P,hp⟩ := (hq _).mp (supported_mono hsub hP)
  let D := inBasis q.symm (T*R)
  have hD : IsUnit D := basis_unit _ (ht.mul hr.unit)
  have hg : inBasis q D = T*R := inBasis_back _ _
  refine ⟨P,zRoot D,⟨lay_unit_back q (hp.symm ▸ he.mul hl.unit),
    zRoot_pd _,hp.symm ▸ hP,basis_root_support _ (hg.symm ▸ hR),?_,?_⟩,hp,?_⟩
  · intro X hx
    have hpu : IsUnit P := lay_unit_back q (by rw [hp]; exact he.mul hl.unit)
    rw [sim_in_basis q (lift_unit hpu),show inBasis q (liftR κ P) = E*L from hp,← basis_norm q X]
    exact hl.cap he (hx E hs)
  · intro X hx
    apply sim_transfer hD (zRoot_pd _).isUnit (root_gram hD).symm
    rw [sim_in_basis q hD,hg,← lay_norm q X]
    exact hr.cap ht ((supported_prod _ _ _ _ (supported_mono Finset.inter_subset_left hx)
      hu).2 disjoint_compl_left)
  · rw [root_gram hD,basis_gram,hg]

theorem gram_rhs {G X Y U : Op ι} (h : zGram X = zGram Y) (hc : Commute X U) :
    zGram (G * (X*U)) = zGram (G * (U*Y)) := by
  rw [hc.eq,← mul_assoc,← mul_assoc]
  unfold zGram at *
  rw [conjTranspose_mul,conjTranspose_mul (G*U) Y,mul_assoc (G*U) X,← mul_assoc X,h,
    mul_assoc (G*U) Y,mul_assoc Y]

end TwoD.B

