import LaneJ.Inputs
import LaneB.IslandState
import LaneB.Trace
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}

theorem rotate_HC (U : Matrix.unitaryGroup ι ℂ) {X : Op ι} (h : HC X) : HC (rotate U X) := by
  refine ⟨?_,(rotate_norm _ _).le.trans h.2⟩
  change star (rotate U X) = _
  rw [← map_star,show star X = X from h.1]

theorem spacing_card {I : Finset (Finset (Torus L))} (hh : 0 < h)
    (hs : ∀ s ∈ I, ∀ t ∈ I, s ≠ t → ∀ x ∈ s, ∀ y ∈ t, 30*h ≤ torusDist x y)
    (hne : ∀ s ∈ I, s.Nonempty) : I.card ≤ L^2 := by
  let x (s : I) := (hne s s.property).choose
  have hx (s : I) : x s ∈ s.val := (hne s s.property).choose_spec
  have hf : Function.Injective x := by
    intro s t he
    by_contra hn
    have h1 := hs s s.property t t.property (fun h => hn (Subtype.ext h)) _ (hx s) _ (hx t)
    rw [he,torus_refl] at h1
    omega
  simpa [Torus,pow_two] using Fintype.card_le_of_injective x hf

def SingleIsland (h m : ℕ) (W : Alg e) (f : TwoD.J.Frame e n) (θ C c : ℝ) :=
  ∀ (F : Tests e) (X : Alg e), HC X →
    let X' := rotate f.basis X
    let W' := rotate f.basis W
    ∀ s : Finset (Torus L), s.Nonempty → Island h m s →
    ∃ (P : Alg e → Alg e) (r a : ℝ), (∀ Y, HC Y → HC (P Y)) ∧
      (∀ Y, Supported e sᶜ (P Y)) ∧
      (∀ t : Finset (Torus L), (∀ x ∈ s, ∀ y ∈ t, 30*h ≤ torusDist x y) →
        ∀ Y, Supported e tᶜ Y → Supported e tᶜ (P Y)) ∧
      rightNorm W' (X'-P X') ≤ r ∧
      (∀ Y, HC Y → rightNorm W' (P X'-P Y) ≤ rightNorm W' (X'-Y) + a) ∧
      r ≤ C*volume L*Real.exp (C*h)*(grad F W X)^θ ∧ a ≤ C*volume L*Real.exp (-c*h)

set_option maxHeartbeats 390000 in
theorem islands_of_steps {W : Alg e} {m : ℕ} {θ C c : ℝ}
    (hh : 0 < h) (hc : 0 ≤ C) (hs : SingleIsland h m W f θ C c) :
    TwoD.J.Islands h m W f θ C c := by
  intro F X hx s hpat
  obtain ⟨I,hi,hgap,rfl⟩ := hpat
  let K := I.filter Finset.Nonempty
  have hk : K ⊆ I := Finset.filter_subset _ _
  have hne (s) (h : s ∈ K) := (Finset.mem_filter.mp h).2
  have hn := spacing_card hh (I := K)
    (fun s h t h' => hgap s (hk h) t (hk h')) hne
  let a := C*volume L*Real.exp (-c*h)
  let r := C*volume L*Real.exp (C*h)*(grad F W X)^θ
  have hst (s) (h' : s ∈ K.toList) :
      IslandStep (rotate f.basis W) (rotate f.basis X) K.toList s r a := by
    have h0 := Finset.mem_toList.mp h'
    obtain ⟨P,b,d,h1,h2,h3,h4,h5,h6,h7⟩ := hs F X hx s (hne _ h0) (hi _ (hk h0))
    refine ⟨P,h1,h2,?_,h4.trans h6,fun Y hy => (h5 Y hy).trans (add_le_add (le_refl _) h7)⟩
    intro Y t ht hY
    by_cases he : s = t
    · subst t; exact h2 Y
    exact h3 t (hgap _ (hk h0) _ (hk (Finset.mem_toList.mp ht)) he) Y hY
  obtain ⟨A,hA,hu,hb⟩ := islands_list _ _ (rotate_HC f.basis hx) K.toList hst
  refine ⟨A,hA,support_iff_miss.mpr ?_,(right_reverse _ _ _).trans_le (hb.trans ?_)⟩
  · intro x hx'
    obtain ⟨u,hu',hx''⟩ := Finset.mem_biUnion.mp (Finset.notMem_compl.mp hx')
    have hm : u ∈ K := Finset.mem_filter.mpr ⟨hu',⟨x,hx''⟩⟩
    exact support_iff_miss.mp (hu u (Finset.mem_toList.mpr hm)) x (Finset.notMem_compl.mpr hx'')
  · have hX : 0 ≤ grad F W X :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hsSq_nonneg _
    have hN : 0 ≤ volume L := by unfold TwoD.J.volume; positivity
    have he : (K.toList.length : ℝ) ≤ volume L := by
      rw [Finset.length_toList]
      exact Nat.cast_le.mpr hn
    apply (mul_le_mul_of_nonneg_right he (by unfold r a; positivity : 0 ≤ r+a)).trans_eq
    unfold r a islandErr
    ring


end TwoD.B
