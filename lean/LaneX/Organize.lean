import LaneX.Positions
import LaneX.Marks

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
variable {i : Torus n} {f : TwoD.J.Frame e n} {p : Fin F.count → Prop}
variable {u k w : ℕ} {a : Axes (Torus L)} {K V : Alg e} {l : Fin F.count → Address}
variable {s : Finset (Torus L)} {α : Address → Prop}

def rateFun (d₀ : ℕ) (r J : ℝ) (z : ℕ) := quoted (slack r) d₀ r J z

def Skew (W : ChartTable d) :=
  ∀ m ∈ W.radii, ∀ z ∈ W.sites, ∀ t, (W.entry m z t)ᴴ = -W.entry m z t

def Within (s : Finset S) (W : ChartTable d) :=
  ∀ m ∈ W.radii, ∀ z ∈ W.sites, ∀ t, Supported d s (W.entry m z t)

theorem filter_within (F : Interaction e) (p : Fin F.count → Prop) (l : Fin F.count → Address)
    (Z : ℝ → Alg e) (s : Finset (Torus L)) (w : ℕ) :
    Within s (collate F p l Z (1/2) s true w) := by
  intro m _ z _ t
  simp only [collate]
  apply supported_sum
  intro j _
  exact TwoD.B.support_iff_miss.mpr fun x hx a b =>
    (TwoD.B.support_iff_miss.mp (project_support s _) x hx a b).neg_left

structure Organized (a : Axes S) (h u k : ℕ) (E : ℝ → ℝ)
    (α : Address → Prop) (X : Alg d) (W : ChartTable d) : Prop where
  list : Listed a h u k E W
  tag : ∀ z ∈ W.sites, α z
  eqn : endFlow W = X

theorem tagged_sites (ht : Tagged p l α) (Z : ℝ → Alg e) (y : ℝ)
    (s : Finset (Torus L)) (b : Bool) (w : ℕ) :
    ∀ z ∈ (collate F p l Z y s b w).sites, α z := by
  intro z hz
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
  exact ht j (Finset.mem_filter.mp hj).2

theorem within_sites (_hf : f.ringSet = margin g) (i : Torus n) :
    vertex g i ⊆ (chart g f i).active := Finset.subset_union_left

theorem segment_local (hk : Supported e s K) (hv : Supported e s V) (t : ℝ) :
    Supported e s (K + t • V) :=
  TwoD.B.support_iff_miss.mpr fun x hx a b =>
    (TwoD.B.support_iff_miss.mp hk x hx a b).add_left
      ((TwoD.B.support_iff_miss.mp hv x hx a b).smul_left _)

theorem filter_organized (hs : Sheet d₀ r J z F) (hl : ListCut F K V p)
    (ht : Tagged p l α) (hp : Positioned (chart g f i) h u k (slack r) F p l)
    (hk : Supported e s K) (hv : Supported e s V) (ha : s ⊆ (chart g f i).active) :
    ∃ W, Organized (chart g f i) h u k (rateFun d₀ r J z) α (restore K V) W ∧ Within s W := by
  let Z := fun t : ℝ => K + (1-t) • V
  obtain ⟨hk',hv'⟩ := list_herm hl
  have hc : Along d₀ r J z Z := by
    refine ⟨by unfold Z; fun_prop,fun _ => segment_herm hk' hv' _,?_⟩
    intro t h'
    exact list_sheet hs hl (show 1-t ∈ Set.Icc (0:ℝ) 1 by constructor <;> linarith [h'.1,h'.2])
  refine ⟨collate F p l Z (1/2) s true (slack r),
    ⟨collate_listed hs hp hl.nonempty hc (.inr rfl) ha _,tagged_sites ht _ _ _ _ _,?_⟩,filter_within F p l Z s (slack r)⟩
  unfold endFlow restore
  congr 1
  funext t
  rw [collate_eq hl hc.herm (by norm_num),project_fixed
    (local_integral (hc.herm t) (segment_local hk hv _) hv (by norm_num))]
  exact (generator_B (hc.herm t) V).symm

theorem spin_organized (hs : Sheet d₀ r J z F) (hl : ListCut F K V p)
    (ht : Tagged p l α) (hp : Positioned (chart g f i) h u k (slack r) F p l)
    (hk : Supported e s K) (hv : Supported e s V) (ha : s ⊆ (chart g f i).active) :
    ∃ W, Organized (chart g f i) h u k (rateFun d₀ r J z) α (spin K V) W ∧ Skew W := by
  let Z := fun t : ℝ => K + t • V
  obtain ⟨hk',hv'⟩ := list_herm hl
  have hc : Along d₀ r J z Z :=
    ⟨by unfold Z; fun_prop,fun _ => segment_herm hk' hv' _,fun _ => list_sheet hs hl⟩
  refine ⟨collate F p l Z 0 s false (slack r),
    ⟨collate_listed hs hp hl.nonempty hc (.inl rfl) ha _,tagged_sites ht _ _ _ _ _,?_⟩,?_⟩
  · unfold endFlow spin
    congr 1
    funext t
    rw [collate_eq hl hc.herm (by norm_num),project_fixed
      (local_integral (hc.herm t) (segment_local hk hv _) hv (by norm_num))]
    exact (generator_A (hc.herm t) V).symm
  · intro m _ z _ t
    simp only [collate,conjTranspose_sum,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    let X := shell (F.supp j) (cutIntegral 0 (Z t) (F.term j)) (m-slack r)
    have hX : Xᴴ = -X := by
      apply shell_anti
      rw [← generator_A (hc.herm t)]
      exact cut_skew (hc.herm t) (F.herm _)
    change (TwoD.B.averageOut sᶜ X)ᴴ = -TwoD.B.averageOut sᶜ X
    rw [TwoD.B.avg_adj,hX,TwoD.B.avg_neg]

theorem angular_organized (hs : Sheet d₀ r J z F) (hl : Large d₀ r J z h)
    (hf : f.ringSet = margin g) (i : Torus n) (u k : ℕ) :
    ∃ W, Organized (chart g f i) h u k (rateFun d₀ r J z) (baseTag h)
      (angularF g F (sectors g e F) i) W := by
  have hh := hl.size
  have hr := hl.radius
  obtain ⟨l,ht,hp⟩ := angular_positions hs (by omega) (by omega) g f i u k
  have hk := (sectors g e F).supp i
  obtain ⟨W,hw,_⟩ := filter_organized hs (sector_cut g F i) ht hp hk
    (supported_sub (inside_local _ _) hk) (within_sites hf i)
  exact ⟨W,hw⟩

theorem per_growth (hs : Sheet d₀ r J z F) (hl : Large d₀ r J z h)
    (hf : f.ringSet = margin g) (i : Torus n) (u k : ℕ) :
    Growth (chart g f i) (growthCost (rateFun d₀ r J z)) (perPatch g F i) := by
  obtain ⟨l,ht,hp⟩ := per_positions hs g f i u k
  have hc : Along d₀ r J z (stepH g F) :=
    ⟨by unfold stepH; fun_prop,step_herm g F,fun _ => step_realized hs hl g⟩
  have hcut : ListCut F 0 (wall F (vertex g i)) (perList g F i) := by
    refine ⟨rfl,?_,fun _ => False,by simp [part],by simp⟩
    intro j hj
    obtain ⟨x,hx,_⟩ := hj.1
    exact ⟨x,hx⟩
  have ha : shellAt g i ⊆ (chart g f i).active := by
    change shellAt g i ⊆ vertex g i ∪ f.ringSet i
    rw [hf]
    exact shell_inc _ _
  have hw := collate_listed hs hp hcut.nonempty hc (Or.inr rfl : (1:ℝ)/2 = 0 ∨ (1:ℝ)/2 = 1/2) ha true
  have hg := (end_growth hw).1
  have he : driveSum (collate F (perList g F i) l (stepH g F) (1/2) (shellAt g i) true
      (slack r)) = perGen g F i := by
    funext t
    rw [collate_eq hcut hc.herm (by norm_num),perGen,root,cut_neg (hc.herm t),map_neg]
    rfl
  unfold endFlow at hg
  rw [he] at hg
  exact hg

end TwoD.X
