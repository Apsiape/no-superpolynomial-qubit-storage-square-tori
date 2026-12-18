import LaneX.Walls
import LaneJ.Separation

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

variable {i j : Torus n}
set_option maxHeartbeats 700000

def margin (g : Mesh L n h) (i : Torus n) :=
  ballOn (vertex g i) (h/50) \ vertex g i

def blockAt (g : Mesh L n h) (i : Torus n) :=
  vertex g i ∪ margin g i

def shellAt (g : Mesh L n h) (i : Torus n) :=
  ballOn (vertex g i) (h/50) ∩ ballOn (vertex g i)ᶜ (h/50)

def buffer (g : Mesh L n h) (i : Torus n) :=
  ballOn (vertex g i) (2*h)

def strip (s : Finset (Torus L)) (u : ℕ) := ballOn s u ∩ ballOn sᶜ u

theorem ball_intro {s : Finset (Torus L)} {x : Torus L} (hx : x ∈ s) (j : ℕ) :
    x ∈ ballOn s j :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,(TwoD.B.torus_refl x).le.trans (Nat.zero_le _)⟩

theorem grow_ball {s : Finset (Torus L)} {a b c : ℕ} (h : a+b ≤ c) :
    ballOn (ballOn s a) b ⊆ ballOn s c := by
  intro x hx
  obtain ⟨_,y,hy,h₁⟩ := Finset.mem_filter.mp hx
  obtain ⟨_,z,hz,h₂⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,hz,
    (TwoD.B.torus_triangle _ _ _).trans ((Nat.add_le_add h₂ h₁).trans h)⟩

theorem near_vertex (g : Mesh L n h) (i : Torus n) :
    blockAt g i = ballOn (vertex g i) (h/50) := by
  ext x
  simp only [blockAt,margin,Finset.mem_union,Finset.mem_sdiff]
  exact ⟨fun hx => hx.elim (fun h' => ball_intro h' _) And.left,
    fun hx => or_iff_not_imp_left.mpr (fun hn => ⟨hx,hn⟩)⟩

theorem buffer_inc (g : Mesh L n h) (i : Torus n) :
    blockAt g i ⊆ buffer g i := by
  rw [near_vertex]
  exact ball_mono _ (by omega)

theorem shell_inc (g : Mesh L n h) (i : Torus n) :
    shellAt g i ⊆ blockAt g i := by
  rw [near_vertex]
  exact Finset.inter_subset_left

theorem block_gap (hh : 0 < h) (hne : i ≠ j)
    {x y : Torus L} (hx : x ∈ buffer g i) (hy : y ∈ buffer g j) :
    h < torusDist x y := by
  obtain ⟨_,a,ha,h₁⟩ := Finset.mem_filter.mp hx
  obtain ⟨_,b,hb,h₂⟩ := Finset.mem_filter.mp hy
  have h₃ := vertex_gap (g := g) ha hb hne
  have h₄ := TwoD.B.torus_triangle a x b
  have h₅ := TwoD.B.torus_triangle x y b
  rw [TwoD.B.torus_symm y b] at h₅
  omega

theorem block_sep (hh : 0 < h) (g : Mesh L n h) (i j : Torus n) (hne : i ≠ j) :
    Disjoint (blockAt g i) (blockAt g j) :=
  Finset.disjoint_left.mpr fun x hx hy => by
    have he := block_gap hh hne (buffer_inc _ _ hx) (buffer_inc _ _ hy)
    rw [TwoD.B.torus_refl] at he
    omega

theorem vertex_sep (hh : 0 < h) (g : Mesh L n h) (i j : Torus n) (hne : i ≠ j) :
    Disjoint (vertex g i) (vertex g j) :=
  (block_sep hh g i j hne).mono Finset.subset_union_left Finset.subset_union_left

theorem margin_out (hh : 0 < h) (g : Mesh L n h) (i : Torus n) :
    margin g i ⊆ (interiors g)ᶜ := by
  intro x hx
  apply Finset.mem_compl.mpr
  intro hi
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hi
  by_cases he : i = j
  · subst j
    exact (Finset.mem_sdiff.mp hx).2 hj
  exact Finset.disjoint_left.mp (block_sep hh g i j he)
    (Finset.mem_union_right _ hx) (Finset.mem_union_left _ hj)

theorem sheet_dist (hs : Sheet d₀ r J z F) {l : Fin F.count} {x y : Torus L}
    (hx : x ∈ F.supp l) (hy : y ∈ F.supp l) :
    torusDist x y ≤ ⌈r⌉₊ := by
  exact_mod_cast ((hs.2 l).2 x hx y hy).trans (Nat.le_ceil r)

theorem cross_strip (hs : Sheet d₀ r J z F) {l : Fin F.count} {s : Finset (Torus L)}
    (hc : crosses s (F.supp l)) : F.supp l ⊆ strip s ⌈r⌉₊ := by
  obtain ⟨⟨x,hx,hx'⟩,hn⟩ := hc
  obtain ⟨y,hy,hy'⟩ := Finset.not_subset.mp hn
  intro a ha
  exact Finset.mem_inter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx',sheet_dist hs hx ha⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,Finset.mem_compl.mpr hy',sheet_dist hs hy ha⟩⟩

theorem wall_local (hs : Sheet d₀ r J z F) (s : Finset (Torus L)) :
    Supported e (strip s ⌈r⌉₊) (wall F s) :=
  part_local F fun _ hc => cross_strip hs hc

theorem families_apart (hs : Sheet d₀ r J z F) (hh : 0 < h) (hr : ⌈r⌉₊ ≤ h)
    {I : Type} [Fintype I] [DecidableEq I] {p : I → Torus n} (hp : Function.Injective p)
    {w : I → Finset (Torus L)} (hw : ∀ i, w i ⊆ buffer g (p i)) : apart F w := by
  rintro l i j ⟨x,hx,hx'⟩ ⟨y,hy,hy'⟩
  apply hp
  by_contra hne
  exact (block_gap hh hne (hw i hx') (hw j hy')).not_ge ((sheet_dist hs hx hy).trans hr)

theorem vertices_apart (hs : Sheet d₀ r J z F) (hh : 0 < h) (hr : ⌈r⌉₊ ≤ h)
    (g : Mesh L n h) : apart F (vertex g) :=
  families_apart (g := g) hs hh hr Function.injective_id (fun _ _ hx => ball_intro hx _)

theorem strip_inc (hr : ⌈r⌉₊ ≤ h/100) (g : Mesh L n h) (i : Torus n) :
    ballOn (strip (vertex g i) ⌈r⌉₊) (h/100) ⊆ shellAt g i := by
  intro x hx
  obtain ⟨_,y,hy,hxy⟩ := Finset.mem_filter.mp hx
  obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hy
  have grow (s : Finset (Torus L)) (hs : y ∈ ballOn s ⌈r⌉₊) :
      x ∈ ballOn s (h/50) :=
    grow_ball (a := ⌈r⌉₊) (b := h/100) (by omega)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hs,hxy⟩)
  exact Finset.mem_inter.mpr ⟨grow _ h₁,grow _ h₂⟩

theorem isolated_strip (hr : ⌈r⌉₊ ≤ h/100) (g : Mesh L n h) (i : Torus n) :
    Disjoint (ballOn (strip (buffer g i) ⌈r⌉₊) (h/100)) (blockAt g i) := by
  rw [near_vertex]
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  obtain ⟨_,y,hy,hyx⟩ := Finset.mem_filter.mp hx
  obtain ⟨_,z,hz,hzy⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp hy).2
  obtain ⟨_,a,ha,hax⟩ := Finset.mem_filter.mp hx'
  apply Finset.mem_compl.mp hz
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,ha,?_⟩
  have h₁ := TwoD.B.torus_triangle a x z
  have h₂ := TwoD.B.torus_triangle x y z
  rw [TwoD.B.torus_symm x y,TwoD.B.torus_symm y z] at h₂
  omega

theorem strip_miss (hr : ⌈r⌉₊ ≤ h/100) (hh : 0 < h) (hne : i ≠ j) (g : Mesh L n h) :
    strip (buffer g i) ⌈r⌉₊ ⊆ (buffer g j)ᶜ := by
  intro x hx
  apply Finset.mem_compl.mpr
  intro he
  obtain ⟨_,y,hy,hyx⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp hx).1
  have := block_gap hh hne hy he
  omega

end TwoD.X
