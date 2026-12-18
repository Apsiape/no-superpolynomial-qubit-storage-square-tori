import LaneX.Select

noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.X
open TwoD.B TwoD.J

set_option linter.unusedSectionVars false

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {F : Interaction e}
variable {d₀ z m : ℕ} {r J β C c A B H Q q : ℝ} {t : PerRates}

set_option maxHeartbeats 1200000
variable {a : Axes S} {u k : ℕ} {E : ℝ → ℝ} {X Y : Alg d} {W : ChartTable d}

def pairCost (E : ℝ → ℝ) := composeRate (growthCost E) (growthCost E)

structure BaseFilters (a : Axes S) (h u k : ℕ) (E : ℝ → ℝ) (A B : ℝ) (Y M N : Alg d) : Prop where
  full : Growth a (pairCost E) Y
  reduced : Growth a (pairCost E) M
  clean : Comparison a h u k .clean A B (Y⁻¹*M)
  circle : Comparison a h u k .circle A B (Y⁻¹*N)
  split : ∃ P Q, M = P*Q ∧ Supported d (inner a u k) P ∧ Supported d (outer a u k) Q
  misses : Supported d (a.active \ farPatch a u k) N

theorem combine_base (hw : Organized a h u k E (baseTag h) X W)
    (hy : Growth a (growthCost E) Y) (hs : Supported d (outer a u k) Y)
    (ha : 0 ≤ A) (hr : pairCost E 14 ≤ A) (hb : E (ask A) ≤ B) :
    BaseFilters a h u k E A B (X*Y)
      (endFlow (selectTerms W (keepClean a h u k))*Y)
      (endFlow (selectTerms W (keepCircle a h u k))*Y) := by
  rw [← hw.eqn]
  refine ⟨growth_mul (end_growth hw.list).1 hy,
    growth_mul (end_growth (select_listed hw.list _)).1 hy,?_,?_,
    separate_clean hw.list hs,separate_circle hw.list hs⟩
  · have h₁ := drop_right (w := .clean) (p := keepClean a h u k) hw.list hy
      (fun s _ z hz hn => ⟨hw.tag z hz,hn⟩) ha hr hb
    simpa only [similarity_apply,Matrix.mul_inv_rev,mul_assoc] using h₁
  · have h₁ := drop_right (w := .circle) (p := keepCircle a h u k) hw.list hy
      (fun s _ z hz hn => ⟨hw.tag z hz,hn⟩) ha hr hb
    simpa only [similarity_apply,Matrix.mul_inv_rev,mul_assoc] using h₁

theorem base_filters (hs : Sheet d₀ r J z F) (hl : Large d₀ r J z h)
    {f : TwoD.J.Frame e n} (hf : f.ringSet = margin g) (i : Torus n)
    (hu : u ≤ 66*h) (hk : k ≤ h) (ha : 0 ≤ A)
    (hr : pairCost (rateFun d₀ r J z) 14 ≤ A) (hb : rateFun d₀ r J z (ask A) ≤ B) :
    ∃ M N, BaseFilters (chart g f i) h u k (rateFun d₀ r J z) A B
      (entire g F (sectors g e F) i) M N := by
  obtain ⟨W,hw⟩ := angular_organized hs hl hf i u k
  have hh : 0 < h := by have := hl.size; omega
  have hp : Supported e (outer (chart g f i) u k) (perPatch g F i) :=
    left_supported (per_cont g F i)
      (fun _ => supported_mono (shell_outer hf hu hk hh i) (project_support _ _)) _
  exact ⟨_,_,combine_base hw (per_growth hs hl hf i u k) hp ha hr hb⟩

theorem four_support (hg : Growth a (pairCost E) Y) (hr : pairCost E 12 ≤ A) (u : ℕ) :
    FourSupport a u Y A := by
  intro i X hx
  rw [four_envelope] at hx ⊢
  exact growth_weaken hg (by norm_num) hr _ _ i X hx

theorem collar_support {f : TwoD.J.Frame e n} {i : Torus n} {M : Alg e}
    (hg : Growth (chart g f i) (pairCost E) M) (hr : pairCost E 64 ≤ A) (u k : ℕ) :
    CollarSupport (chart g f i) u k M A := by
  intro x hx j X hX
  exact growth_weaken hg (by norm_num) hr ((chart g f i).R x) ((chart g f i).d x) j X
    (supported_mono (site_envelope _ _ _ _ _) hX)

end TwoD.X
