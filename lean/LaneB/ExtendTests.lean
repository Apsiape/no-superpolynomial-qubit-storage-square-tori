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

theorem zero_shadow {X : Alg d} {s : Finset S} (hx : X.IsHermitian)
    (h : ∀ T, Supported d s T → quad X T = 0) :
    averageOut sᶜ X = 0 := by
  have hs : Supported d s (averageOut sᶜ X) := by simpa using avg_support sᶜ X
  have hh := shadow_herm hx sᶜ
  have hp := shadow_pos hh hs (fun T ht => (by rw [shadow_quad _ ht,h T ht]))
  have hs' : Supported d s (-averageOut sᶜ X) := by
    simpa using supported_scale hs (-1:ℝ)
  have hn := shadow_pos hh.neg hs' (fun T ht => by
    rw [← neg_one_smul ℝ,quad_scale,shadow_quad _ ht,h T ht,mul_zero])
  exact le_antisymm (neg_nonneg.mp hn.nonneg) hp.nonneg

theorem trace_shadow {X : Alg d} {s u v : Finset S} (hs : u ∩ v ⊆ s)
    (hx : Supported d u X) (hm : averageOut sᶜ X = 0)
    {T : Alg d} (ht : Supported d v T) : trace (X*T) = 0 := by
  have he : vᶜ ∪ uᶜ = (vᶜ ∪ uᶜ) ∪ sᶜ := by
    symm
    apply Finset.union_eq_left.mpr
    intro x h
    by_cases hj : x ∈ v
    · exact Finset.mem_union_right _ (Finset.mem_compl.mpr
        fun hu => Finset.mem_compl.mp h (hs (Finset.mem_inter.mpr ⟨hu,hj⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_compl.mpr hj)
  have hx' : Supported d (uᶜ)ᶜ X := by simpa
  have ht' : Supported d (vᶜ)ᶜ T := by simpa
  have hz (t : Finset S) : averageOut t (0 : Alg d) = 0 :=
    norm_le_zero_iff.mp (by simpa using (avg_norm t (0 : Alg d)))
  rw [← avg_fixed hx',← avg_fixed ht',← avg_pair,avg_union,he,← avg_union,hm,hz,zero_mul,trace_zero]

theorem trace_extend {A B : Alg d} {s u v : Finset S} (hs : u ∩ v ⊆ s)
    (ha : A.IsHermitian) (hb : B.IsHermitian) (hA : Supported d u A)
    (hB : Supported d u B) (h : ∀ T, Supported d s T → quad A T = quad B T)
    {T : Alg d} (ht : Supported d v T) : trace (A*T) = trace (B*T) := by
  have h0 := zero_shadow (s := s) (ha.sub hb) (fun T hT => by rw [quad_sub,h T hT,sub_self])
  have he := trace_shadow hs (supported_sub hA hB) h0 ht
  rwa [sub_mul,trace_sub,sub_eq_zero] at he

theorem trace_drawn {A : Alg (doubled e)} {B : Alg e} {s t : Finset (Torus L)}
    {b : Bool} {u v : Finset (Slots L)} (hs : u ∩ v ⊆ chosen b s t)
    (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hA : Supported (doubled e) u A) (hB : Supported (doubled e) u (padded b s B))
    (h : ∀ T, Supported e t T → quad A (drawn e b s T) = quad B T)
    {T : Alg (doubled e)} (ht : Supported (doubled e) v T) :
    trace (A*T) = trace (padded b s B*T) := by
  refine trace_extend hs ha (padded_herm hb _ _) hA hB ?_ ht
  intro X hx
  obtain ⟨U,hu,rfl⟩ := chosen_exists hx
  rw [quad_padded,h U hu]


end TwoD.B
