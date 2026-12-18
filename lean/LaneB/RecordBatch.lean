import LaneB.RecordTable
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}

variable {W : Alg e} {C ε η : ℝ} {s : Finset (Torus L)}

variable {P : Torus n → Bool → Alg (doubled e)} {is : List (Torus n)}

theorem recorded_law {m : ℕ} (he : Exterior g W f C) (hp : ∀ i b, Protects g f i b ε η (P i b))
    (hs : is.Nodup) (hm : is.length = m) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hε' : price m*ε ≤ 1) (hη' : price m*η ≤ 1)
    (loss : Fin (m+1) → Finset (Torus n)) (hl : ∀ i j, is[i.val]? = some j → j ∈ loss i) :
    ∃ A : Fin (m+1) → Fin (m+1) → Alg (doubled e),
      (∀ i j, (A i j).PosSemidef ∧ Supported (doubled e) (is.toFinset.biUnion (outputSites g f)) (A i j)) ∧
      ∀ b i T, Supported e (retained g b (holes g is.toFinset) (loss i)) T →
        boundedRel (recordK m*ε)
          (∑ j, quad (registers b A i j) (drawn e b (holes g is.toFinset) T))
          (unitWeight m * quad (is.map f.patch).prod T) := by
  subst m
  let c := (Fintype.card (Config e) : ℝ)⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  let A := routedTable g f P is false
  refine ⟨fun i j => c • A i j,?_,?_⟩
  · intro i j
    obtain ⟨hx,hy⟩ := routed_pos he hp hs hε hη hε' hη' i j
    exact ⟨hx.smul hc,supported_scale hy c⟩
  · intro b i T ht
    have h := record_scaled hc (routed_test he hp hs hε hη hε' hη' b i (hl i) ht)
    have hb (j) : registers b (fun i j => c • A i j) i j = c • registers b A i j := by
      cases b <;> rfl
    have hc' : recordK is.length*ε = cost (price is.length*ε) is.length := by
      rw [recordK,cost,mul_assoc _ (price is.length) ε]
    simp only [hb,quad_scale,← Finset.mul_sum,hc']
    rw [mul_left_comm c (unitWeight is.length),← quad_scale] at h
    change boundedRel _ _ (unitWeight is.length * quad (padded b (holes g is.toFinset)
      (is.map f.patch).prod) _) at h
    rw [quad_padded] at h
    exact h


end TwoD.B
