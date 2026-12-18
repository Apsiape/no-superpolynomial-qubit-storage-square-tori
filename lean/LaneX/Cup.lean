import LaneX.Slots

noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.X
open TwoD.B
open TwoD.J (Mesh Slots doubled drawn route layers original)

set_option linter.unusedSectionVars false

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {F : Interaction e}
variable {d₀ z m : ℕ} {r J β C c A B H Q q : ℝ} {t : PerRates}

set_option maxHeartbeats 480000

variable {s t w : Finset (Torus L)} {X : Alg e} {P Q : Alg (doubled e)}

theorem single_sup (d : Sites S) (x : S) (a b : Local d x) :
    Supported d {x} (unitAt d x a b) :=
  support_iff_miss.mpr fun y hy i j => unit_comm
    (fun h => hy (Finset.mem_singleton.mpr h.symm)) _ _ _ _

theorem transpose_unit (d : Sites S) (x : S) (a b : Local d x) :
    (unitAt d x a b)ᵀ = unitAt d x b a := by
  ext i j
  have iff' : (∀ y, y ≠ x → j y = i y) ↔ (∀ y, y ≠ x → i y = j y) :=
    ⟨fun h y hy => (h y hy).symm,fun h y hy => (h y hy).symm⟩
  simp only [transpose_apply,unitAt,site,of_apply,single_apply]
  split_ifs <;> first | rfl | tauto

theorem mask_t (s : Finset S) (a b : Config d) : (mask s a b)ᵀ = mask s b a := by
  ext i j
  have h := congrArg (fun X : Alg d => X i j) (mask_adjoint s a b)
  simpa [mask,apply_ite] using h

theorem sup_t {s : Finset S} {X : Alg d} (hx : Supported d s X) : Supported d s Xᵀ := by
  obtain ⟨Y,rfl⟩ := hx
  refine ⟨Yᵀ,?_⟩
  ext i j
  have he : (∀ x ∉ s, j x = i x) ↔ (∀ x ∉ s, i x = j x) :=
    ⟨fun h x hx => (h x hx).symm,fun h x hx => (h x hx).symm⟩
  simp only [transpose_apply,embed_out,he]

structure Cup (e : Sites (Torus L)) (s : Finset (Torus L)) (P : Alg (doubled e)) : Prop where
  pos : 0 ≤ P
  sites : Supported (doubled e) (layers s) P
  flat : keep (doubled e) (face L) P = 1
  old : ∀ w : Finset (Torus L), s ⊆ w → keep (doubled e) (ports w Finset.univ) P = 1
  flip : ∀ x ∈ s, ∀ i j, hid e (unitAt e x i j)*P = vis e (unitAt e x j i)*P

theorem disjoint_layers (hd : Disjoint s t) : Disjoint (layers s) (layers t) :=
  Finset.disjoint_left.mpr fun _ hs ht => Finset.disjoint_left.mp hd
    (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp ht).2

theorem cup_flip (hp : Cup e s P) (hx : Supported e s X) :
    hid e X * P = vis e Xᵀ * P := by
  have hmask (a b : Config e) : ∀ t ⊆ s,
      hid e (mask t a b) * P = vis e (mask t b a) * P := by
    intro t
    induction t using Finset.induction_on with
    | empty => intros; simp [mask_empty]
    | @insert x t hxt ih =>
      intro ht
      have he (a b : Config e) :
          mask (insert x t) a b = unitAt e x (a x) (b x)*mask t a b := by
        rw [← Finset.singleton_union,← mask_union (Finset.disjoint_singleton_left.mpr hxt),
          mask_single,unitAt]
      have h₁ := hp.flip x (ht (Finset.mem_insert_self ..)) (a x) (b x)
      have h₂ : Commute (unitAt e x (b x) (a x)) (mask t b a) := by
        rw [unit_mask]
        exact mask_commute (Finset.disjoint_singleton_left.mpr hxt) _ _ _ _
      rw [he,he,map_mul,map_mul,mul_assoc,ih (Finset.Subset.trans (Finset.subset_insert _ _) ht),
        ← mul_assoc,(vis_hid _ _).symm.eq,mul_assoc,h₁,← mul_assoc,← map_mul,← h₂.eq,map_mul]
  obtain ⟨Y,rfl⟩ := hx
  rw [embed_expand]
  simp only [transpose_sum,transpose_smul,mask_t,map_sum,map_smul,Matrix.sum_mul,
    smul_mul_assoc,hmask _ _ _ (Finset.Subset.refl _)]

theorem cup_return (hp : Cup e s P) (hx : Supported e s X) :
    P * hid e X = P * vis e Xᵀ := by
  have ht := congrArg Matrix.conjTranspose (cup_flip hp (sup_star hx))
  have hh : Pᴴ = P := hp.pos.posSemidef.isHermitian.eq
  unfold hid vis at ht ⊢
  rw [conjTranspose_mul,conjTranspose_mul,hh,← wire_star,← wire_star,
    conjTranspose_conjTranspose,show (Xᴴᵀ)ᴴ = Xᵀ by ext; simp] at ht
  exact ht

theorem cup_union (hp : Cup e s P) (hq : Cup e t Q) (hd : Disjoint s t) :
    Cup e (s ∪ t) (P*Q) := by
  have he : layers (s ∪ t) = layers s ∪ layers t := by ext; simp [layers]
  refine ⟨sep_mul (disjoint_layers hd) hp.sites hq.sites hp.pos hq.pos,
    he.symm ▸ (supported_prod _ _ _ _ hp.sites hq.sites).1,?_,?_,?_⟩
  · rw [keep_product _ (disjoint_layers hd) hp.sites hq.sites,hp.flat,hq.flat,mul_one]
  · intro w hw
    rw [keep_product _ (disjoint_layers hd) hp.sites hq.sites,hp.old w
      (Finset.subset_union_left.trans hw),hq.old w (Finset.subset_union_right.trans hw),mul_one]
  · intro x hx i j
    rcases Finset.mem_union.mp hx with hs|ht
    · rw [← mul_assoc,hp.flip x hs,mul_assoc]
    · rw [(commute_of hp.sites hq.sites (disjoint_layers hd)).eq,← mul_assoc,hq.flip x ht,mul_assoc]

end TwoD.X
