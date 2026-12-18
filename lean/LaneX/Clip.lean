import LaneX.Slots
import LaneB.FlagSlack
import LaneX.Branches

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


open TwoD.J (quad retained vertex SingleOutput patchSites outputSites)
set_option maxHeartbeats 600000
variable {i : Torus n} {b : Bool} {f : TwoD.J.Frame e n} {s : Finset (Torus L)}

theorem move_test {s t : Finset S} {X : Alg d} (hx : Supported d s X) :
    ∃ Y, Supported d s Y ∧ ∀ A : Alg d, quad (keep d t A) X = quad A Y := by
  let B := keep d t (Xᴴ*X)
  have hp : 0 ≤ B := keep_nn _ (posSemidef_conjTranspose_mul_self _).nonneg
  have hb : Supported d s B := keep_restrict t (sup_mul (sup_star hx) hx)
  have he : (CFC.sqrt B)ᴴ * CFC.sqrt B = B := by
    rw [show (CFC.sqrt B)ᴴ = CFC.sqrt B from (CFC.sqrt_nonneg _).isSelfAdjoint]
    exact CFC.sqrt_mul_sqrt_self _ hp
  exact ⟨_,sqrt_support hb,fun A => by rw [quad,keep_pair,quad,he]⟩

theorem route_inside (g : Mesh L n h) (f : TwoD.J.Frame e n) (i : Torus n) (c : Bool) :
    chosen c (vertex g i) (patchSites g f i) ⊆ outputSites g f i := by
  intro p hp
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
  by_cases h : x ∈ vertex g i
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simp [route,h],(Finset.mem_union.mp hx).resolve_left h⟩)

theorem route_test {G : Alg e} (hg : Supported e (patchSites g f i) G)
    (c : Bool) {X : Alg e} (hx : Supported e (retained g c (vertex g i) ∅) X)
    (P : Alg (doubled e)) :
    ∃ Y : Alg e, Supported e (retained g c (vertex g i) ∅) Y ∧
      quad (keep (doubled e) (outputSites g f i) P) (drawn e c (vertex g i) X) =
        quad P (drawn e c (vertex g i) Y) ∧ quad G X = quad G Y := by
  obtain ⟨W,hw,ht⟩ := move_test (t := outputSites g f i) (drawn_support hx c (vertex g i))
  obtain ⟨Y,hy,rfl⟩ := chosen_exists hw
  have hs : Supported (doubled e) (outputSites g f i) (padded c (vertex g i) G) :=
    sup_smul _ (supported_mono (route_inside ..) (drawn_support hg _ _))
  refine ⟨Y,hy,ht P,?_⟩
  have he := ht (padded c (vertex g i) G)
  rwa [keep_fixed hs,quad_padded,quad_padded] at he

theorem route_away {G : Alg e} (s : Finset (Torus L)) :
    drawn e false s G = vis e G := by
  have he : route false s = route true ∅ := by
    funext x
    by_cases h : x ∈ s <;> simp [route,h]
  change drawn e false s G = drawn e true ∅ G
  exact drawn_congr (fun _ _ => congrFun he _) (one_support _ _)

theorem route_old (v : Finset (Torus L)) (T : Alg e) :
    reroute true v (vis e T) = wire e v T := by
  change reroute true v (drawn e true ∅ T) = drawn e true v T
  simpa only [Finset.empty_union] using
    reroute_drawn (e := e) (s := v) (u := ∅) (Finset.disjoint_empty_right _) true T

theorem reroute_back (s : Finset (Torus L)) (X : Alg (doubled e)) :
    reroute true s (reroute true s X) = X := by
  ext i j
  change X ((toggleCfg e true s).symm (toggleCfg e true s i))
    ((toggleCfg e true s).symm (toggleCfg e true s j)) = X i j
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

theorem reroute_quad (s : Finset (Torus L)) (X Y : Alg (doubled e)) :
    quad (reroute true s X) Y = quad X (reroute true s Y) := by
  unfold quad
  rw [← reroute_adj,← reroute_mul]
  conv => rhs; rw [← reroute_trace true s]
  rw [reroute_mul,reroute_back]

def orient (b : Bool) (v : Finset (Torus L)) (P : Alg (doubled e)) :=
  if b then P else reroute true v P

theorem orient_pair (b c : Bool) (v : Finset (Torus L)) (P : Alg (doubled e)) (X : Alg e) :
    quad (orient b v P) (drawn e c v X) =
      if c = b then quad P (wire e v X) else quad P (vis e X) := by
  cases b <;> cases c <;> simp only [orient,Bool.false_eq_true,ite_true,ite_false,
    route_away,reroute_quad,route_old,reduceCtorEq]
  · change quad P (reroute true v (wire e v X)) = quad P (vis e X)
    rw [← route_old,reroute_back]
  all_goals rfl

theorem output_of_views {G W : Alg e} (hg : Supported e (patchSites g f i) (amp G W))
    {P : Alg (doubled e)} (hp : 0 ≤ P) {l u : ℝ}
    (ho : ∀ T : Alg e, Supported e (retained g b (vertex g i) ∅) T →
      quad P (wire e (vertex g i) T) = quad (amp G W) T)
    (hn : ∀ T : Alg e, Supported e (retained g (!b) (vertex g i) ∅) T →
      l*quad (amp G W) T ≤ quad P (vis e T) ∧ quad P (vis e T) ≤ u*quad (amp G W) T) :
    SingleOutput g f i b G W l u := by
  have hq : 0 ≤ orient b (vertex g i) P := by
    unfold orient
    split
    · exact hp
    · exact (hp.posSemidef.submatrix _).nonneg
  refine ⟨_,(keep_nn _ hq).posSemidef,keep_support _ _,?_⟩
  intro c X hx
  obtain ⟨Y,hy,h₁,h₂⟩ := route_test hg c hx (orient b (vertex g i) P)
  dsimp only
  change if c = b then _ = quad (amp G W) X else l*quad (amp G W) X ≤ _ ∧ _ ≤ u*quad (amp G W) X
  rw [h₁,h₂,orient_pair]
  split
  · next h => subst c; exact ho _ hy
  · next h =>
    have he : c = !b := by cases b <;> cases c <;> simp_all
    subst c
    exact hn _ hy

end TwoD.X
