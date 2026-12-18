import LaneJ.Inputs

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {S : Type} [Fintype S] [DecidableEq S] {a : Axes S}
variable {h r k i s j : ℕ} {e : Track} {b : Bool} {w : Removal} {x : S}
open Real
set_option maxHeartbeats 1600000

structure RangeOK (h r k : ℕ) : Prop where
  large : 100 ≤ k
  thin : 10*k ≤ h
  lo : 54*h ≤ r
  hi : r ≤ 66*h

def spanAt (k s : ℕ) := 100000*(k+s+1)

def located (h r k i s : ℕ) (e : Track) (rapid : Bool) :=
  (i ≤ spanAt k s ∨ offset i r ≤ spanAt k s) ∧
  offset (radial h r k i e) r ≤ spanAt k s ∧ transverse k i e ≤ spanAt k s ∧
  (rapid = true → k ≤ 1000*s)

theorem separated_rims (h₀ : RangeOK h r k) (he : base h i e)
    (hn : 100*offset (radial h r k i e) r ≤ 6*(100*k+transverse k i e)+106*s) :
    located h r k i s e false ∧ (e ≠ .ray → h ≤ s) := by
  rcases h₀ with ⟨_,ht,hl,hu⟩
  cases e <;> simp [base,located,radial,transverse,spanAt,offset] at * <;> omega

theorem clean_gap (h₀ : RangeOK h r k) (he : dropped a h r k i s e .clean) :
    located h r k i s e false := by
  obtain ⟨hb,hn⟩ := he
  apply (separated_rims h₀ hb _).1
  by_contra hx
  apply hn
  by_cases hc : radial h r k i e ≤ r
  · left
    intro x ha
    obtain ⟨hm,h1,h2⟩ := Finset.mem_filter.mp ha
    unfold offset at hx h1 h2
    exact Finset.mem_filter.mpr ⟨hm,by omega⟩
  · right
    intro x ha
    obtain ⟨hm,h1,h2⟩ := Finset.mem_filter.mp ha
    unfold offset at hx h1 h2
    exact Finset.mem_filter.mpr ⟨hm,by omega⟩

theorem circle_gap (h₀ : RangeOK h r k) (he : dropped a h r k i s e .circle) :
    located h r k i s e true := by
  obtain ⟨hb,hn⟩ := he
  obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp hn
  obtain ⟨_,h1,h2⟩ := Finset.mem_filter.mp hx
  obtain ⟨hz,h3⟩ := Finset.mem_filter.mp hy
  have h4 := (Finset.mem_filter.mp hz).2
  unfold offset at h1 h2 h4
  have hg := separated_rims (s := s) h₀ hb (by unfold offset; omega)
  exact ⟨hg.1.1,hg.1.2.1,hg.1.2.2.1,fun _ => by
    by_cases eh : e = .ray
    · rw [eh,transverse] at h2; omega
    · have := hg.2 eh; have := h₀.thin; omega⟩

theorem cut_gap (he : edge h r k i b e) (hn : ¬smallBall k (transverse k i e) s)
    (c : Bool) : located h r k i s e c := by
  cases e <;> simp [edge,smallBall,located,radial,edgeWidth,transverse,spanAt,offset] at * <;> omega

theorem hat_gap (he : dropped a h r k i s e (.hat b)) : located h r k i s e (steep (.hat b)) := by
  obtain ⟨hc,hn⟩ := he
  by_cases hs : smallBall k (transverse k i e) s
  · have hm : ¬(b = true → longSide e ∧ 2*k < i) := fun h => hn ⟨hs,h⟩
    clear hn hs
    cases b <;> cases e <;>
      simp [edge,longSide,steep,located,radial,edgeWidth,transverse,spanAt,offset]
        at * <;> omega
  exact cut_gap hc hs _

theorem smear_gap (he : dropped a h r k i s e .averageU) : located h r k i s e true := by
  obtain ⟨rfl,hi,hn⟩ := he
  have ht : k ≤ 1000*s := by
    by_contra hh
    apply hn
    intro x ha
    obtain ⟨hm,h1,h2⟩ := Finset.mem_filter.mp ha
    simp only [radial,transverse] at h1 h2
    unfold offset at h1 h2
    exact Finset.mem_filter.mpr ⟨hm,by omega,by unfold offset; omega⟩
  simp [located,spanAt,radial,transverse,offset]; omega

theorem root_gaps (h₀ : RangeOK h r k) (he : dropped a h r k i s e w) :
    located h r k i s e (steep w) := by
  cases w with
  | clean => exact clean_gap h₀ he
  | circle => exact circle_gap h₀ he
  | truncU => exact cut_gap he.1 he.2 _
  | hat => exact hat_gap he
  | averageU => exact smear_gap he

theorem recenter (h₀ : RangeOK h r k) (he : dropped a h r k i s e w) (j : ℕ) :
    rootBall a h r k i e j ⊆ fourBalls a r (spanAt k s+j) := by
  intro x hx
  obtain ⟨hm,h1,h2⟩ := Finset.mem_filter.mp hx
  obtain ⟨_,h3,h4,_⟩ := root_gaps h₀ he
  unfold offset at h1 h2 h3
  exact Finset.mem_filter.mpr ⟨hm,by omega,by omega,by omega⟩

end TwoD.J
