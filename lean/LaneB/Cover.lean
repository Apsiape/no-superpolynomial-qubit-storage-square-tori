import LaneB.Visible
import LaneB.Compare
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


def Admissible (π : Alg d →L[ℂ] Op ι) (D : Op ι) (s : Finset S) (c : ℝ) :=
  ∀ U : Alg d, U ∈ unitary (Alg d) → Supported d s U → ‖similarity D (π U)‖ ≤ c

def Realizes (π : Alg d →L[ℂ] Op ι) (D : Op ι) (s : Finset S) (c : ℝ)
    (F : Set (Alg d)) : Prop :=
  1 ∈ F ∧ (∀ U ∈ F, ∀ V ∈ F, U*V ∈ F) ∧ (∀ U ∈ F, Uᴴ ∈ F) ∧
  (∀ U ∈ F, U ∈ unitary (Alg d) ∧ Supported d s U ∧ ‖similarity D (π U)‖ ≤ c) ∧
  (∀ Y : Op ι, (∀ U ∈ F, Commute (π U) Y) →
    ∀ X, Supported d s X → Commute (π X) Y)

def Covered (π : Alg d →L[ℂ] Op ι) (D : Op ι) (s : Finset S) (c : ℝ) :=
  ∃ F, Realizes π D s c F

theorem support_one (d : Sites S) (s : Finset S) : Supported d s 1 :=
  ⟨1,(embed_identity d s).symm⟩

theorem cover_single {π : Alg d →L[ℂ] Op ι} {D : Op ι} {s : Finset S} {c : ℝ}
    (h : Admissible π D s c) : Covered π D s c := by
  let F := {U : Alg d | U ∈ unitary (Alg d) ∧ Supported d s U}
  refine ⟨F,⟨one_mem _,support_one d s⟩,?_,?_,?_,?_⟩
  · exact fun _ hu _ hv => ⟨mul_mem hu.1 hv.1,support_pair hu.2 hv.2⟩
  · exact fun _ hu => ⟨unitary_star hu.1,supported_adjoint hu.2⟩
  · exact fun U hu => ⟨hu.1,hu.2,h U hu.1 hu.2⟩
  · exact fun Y hy _ hx => commute_region (fun U hu hs => hy _ ⟨hu,hs⟩) hx

theorem cover_pair {π : Alg d →L[ℂ] Op ι} {D : Op ι} {s t : Finset S} {b c : ℝ}
    (hπ : Visible π) (hd : IsUnit D) (hs : Covered π D s b) (ht : Covered π D t c)
    (h : Disjoint s t) : Covered π D (s ∪ t) (b*c) := by
  obtain ⟨F,hF,hFm,hFa,hFu,hFc⟩ := hs
  obtain ⟨G,hG,hGm,hGa,hGu,hGc⟩ := ht
  let H := {A : Alg d | ∃ U ∈ F, ∃ V ∈ G, A = U*V}
  have hc {U V : Alg d} (hu : U ∈ F) (hv : V ∈ G) : Commute U V :=
    (supported_prod _ _ _ _ (hFu _ hu).2.1 (hGu _ hv).2.1).2 h
  refine ⟨H,⟨1,hF,1,hG,(one_mul _).symm⟩,?_,?_,?_,?_⟩
  · rintro _ ⟨U,hu,V,hv,rfl⟩ _ ⟨P,hp,Q,hq,rfl⟩
    refine ⟨_,hFm U hu P hp,_,hGm V hv Q hq,?_⟩
    rw [mul_assoc,← mul_assoc V,← (hc hp hv).eq]
    simp only [mul_assoc]
  · rintro _ ⟨U,hu,V,hv,rfl⟩
    refine ⟨_,hFa U hu,_,hGa V hv,?_⟩
    rw [conjTranspose_mul,(hc (hFa U hu) (hGa V hv)).eq]
  · rintro _ ⟨U,hu,V,hv,rfl⟩
    obtain ⟨h1,h2,h3⟩ := hFu U hu
    obtain ⟨k1,k2,k3⟩ := hGu V hv
    refine ⟨mul_mem h1 k1,(supported_prod _ _ _ _ h2 k2).1,?_⟩
    rw [hπ.2.1,similarity_mul hd]
    exact (norm_mul_le _ _).trans (mul_le_mul h3 k3 (norm_nonneg _) ((norm_nonneg _).trans h3))
  · intro Y hy X hx
    have hf := hFc Y (fun U hu => hy U ⟨U,hu,1,hG,(mul_one U).symm⟩)
    have hg := hGc Y (fun V hv => hy V ⟨1,hF,V,hv,(one_mul V).symm⟩)
    refine commute_from_sites hπ ?_ hx
    intro x hu a b
    rcases Finset.mem_union.mp hu with h|h
    · exact hf _ (supported_mono (Finset.singleton_subset_iff.mpr h) (unit_supported x a b))
    · exact hg _ (supported_mono (Finset.singleton_subset_iff.mpr h) (unit_supported x a b))

theorem cover_add {π : Alg d →L[ℂ] Op ι} {D : Op ι} {s t : Finset S} {b c : ℝ}
    (hπ : Visible π) (hd : IsUnit D) (hs : Covered π D s b) (ht : Admissible π D t c) :
    Covered π D (s ∪ t) (b*c) := by
  have h : Admissible π D (t \ s) c :=
    fun U hu hv => ht U hu (supported_mono Finset.sdiff_subset hv)
  have e : s ∪ (t \ s) = s ∪ t := by ext; simp
  rw [← e]
  exact cover_pair hπ hd hs (cover_single h)
    (Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx)

theorem free_admissible {π : Alg d →L[ℂ] Op ι} {D : Op ι} {s : Finset S}
    (hπ : Visible π) (hd : IsUnit D) (h : ∀ X, Supported d s X → Commute (π X) D) :
    Admissible π D s 1 := by
  intro U hu hs
  rw [similarity_fixed hd (h U hs)]
  exact unitary_bound (visible_unit hπ hu)


end TwoD.B
