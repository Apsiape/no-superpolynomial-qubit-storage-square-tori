import LaneB.Regional
import LaneB.EchoFar
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


theorem admissible_trace {s : Finset S} {W : Op (Config d × κ)} {Y : Alg d}
    {b : ℝ} (hb : 0 ≤ b) (hw : IsUnit W) (hy : IsUnit Y)
    (he : trOut (W*Wᴴ) = Y*Yᴴ) (h : Admissible (d := d) (liftC κ) W s b) :
    Admissible (ContinuousLinearMap.id ℂ (Alg d)) Y s b := by
  intro U hu hs
  have hh := trOut_mono (weighted_amp_bound hw (h U hu hs))
  change trOut (amp (U ⊗ₖ (1:Op κ)) (W*Wᴴ)) ≤ _ at hh
  rw [trOut_amp,trOut_smul,he] at hh
  change ‖similarity Y U‖ ≤ b
  rw [similarity_apply,mul_assoc]
  apply relative_norm hy hb
  simpa only [amp,conjTranspose_mul,mul_assoc] using hh

theorem region_four {π : Alg d →L[ℂ] Op ι} {D : Op ι} {s t u v f : Finset S} {b : ℝ}
    (hπ : Visible π) (hd : IsUnit D) (hb : 0 < b)
    (hs : Admissible π D s b) (ht : Admissible π D t b) (hu : Admissible π D u b)
    (hv : Admissible π D v b) (hf : ∀ X, Supported d f X → Commute (π X) D)
    {X : Alg d} (hx : Supported d (s ∪ t ∪ u ∪ v ∪ f) X) :
    ‖similarity D (π X)‖ ≤ b^8*‖X‖ := by
  have h1 := cover_add hπ hd (cover_single hs) ht
  have h2 := cover_add hπ hd h1 hu
  have h3 := cover_add hπ hd h2 hv
  have h4 := cover_add hπ hd h3 (free_admissible hπ hd hf)
  exact (region_operator hπ hd (by positivity) h4 hx).trans_eq (by ring)

theorem on_four_balls {L : ℕ} {e : Sites (Torus L)} {π : Alg e →L[ℂ] Op ι}
    {D : Op ι} {B k : ℝ} (hπ : Visible π) (hd : IsUnit D)
    (hb : 0 < B) (h : ∀ x : Torus L, ∀ j : ℕ,
      Admissible π D (ballOn {x} j) (B * Real.exp (k*j)))
    (x y z w : Torus L) (j : ℕ) {f : Finset (Torus L)}
    (hf : ∀ X, Supported e f X → Commute (π X) D)
    {X : Alg e}
    (hx : Supported e (ballOn {x} j ∪ ballOn {y} j ∪ ballOn {z} j ∪ ballOn {w} j ∪ f) X) :
    ‖similarity D (π X)‖ ≤ B^8 * Real.exp (8*k*j) * ‖X‖ := by
  apply (region_four hπ hd (by positivity : 0 < B*Real.exp (k*j))
    (h x j) (h y j) (h z j) (h w j) hf hx).trans_eq
  rw [mul_pow,← Real.exp_nat_mul]
  push_cast
  rw [mul_assoc (8:ℝ)]

theorem admit_four {L : ℕ} {e : Sites (Torus L)}
    {π : Alg e →L[ℂ] Op ι} {D : Op ι} {B k : ℝ} (hπ : Visible π) (hd : IsUnit D)
    (hb : 0 < B) (h : ∀ x : Torus L, ∀ j : ℕ,
      Admissible π D (ballOn {x} j) (B * Real.exp (k*j)))
    (x y z w : Torus L) (j : ℕ) {s : Finset (Torus L)}
    (hs : s ⊆ ballOn {x} j ∪ ballOn {y} j ∪ ballOn {z} j ∪ ballOn {w} j) :
    Admissible π D s (B^8 * Real.exp (8*k*j)) := by
  intro X hu hx
  have hf : ∀ Y, Supported e ∅ Y → Commute (π Y) D := by
    intro Y hy
    apply commute_from_sites (s := ∅) hπ _ hy
    simp
  have hg := on_four_balls hπ hd hb h x y z w j (f := ∅) hf
    (supported_mono (Finset.Subset.trans hs Finset.subset_union_left) hx)
  exact hg.trans (mul_le_of_le_one_right (by positivity) (unitary_bound hu))


theorem four_region_bound {L : ℕ} {e : Sites (Torus L)}
    {D : Alg e} {B k : ℝ} (hd : IsUnit D)
    (hb : 0 < B) (h : ∀ x : Torus L, ∀ j : ℕ,
      RegionBound D (ballOn {x} j) (B * Real.exp (k*j)))
    (x y z w : Torus L) (j : ℕ) {s : Finset (Torus L)}
    (hs : s ⊆ ballOn {x} j ∪ ballOn {y} j ∪ ballOn {z} j ∪ ballOn {w} j) :
    RegionBound D s (B^8 * Real.exp (8*k*j)) := by
  exact admit_four (visible_id e) hd hb h x y z w j hs

end TwoD.B
