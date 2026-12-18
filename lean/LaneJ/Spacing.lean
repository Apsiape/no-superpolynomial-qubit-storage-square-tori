import LaneJ.Separation
import LaneJ.Cover

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {L n h : ℕ} {g : Mesh L n h} {b : Bool}
set_option maxHeartbeats 900000

def incident (b : Bool) (i : Torus n) :=
  Finset.univ.filter fun j => torusDist i j ≤ 1 ∧ colour j = b

def chunk (g : Mesh L n h) (b : Bool) (i : Torus n) :=
  vertex g i ∪ (incident b i).biUnion (trimmed g)

def cluster (g : Mesh L n h) (b : Bool) (l : Finset (Torus n)) (i : Torus n) :=
  (component l i).biUnion (chunk g b)

def loose (l : Finset (Torus n)) (b : Bool) :=
  Finset.univ.filter (fun j => colour j = b ∧ ∀ i ∈ l, 1 < torusDist i j)

def erased (g : Mesh L n h) (b : Bool) (l : Finset (Torus n)) :=
  tape g b ∪ l.biUnion (vertex g)

theorem incident_count (i : Torus n) (b : Bool) : (incident b i).card ≤ 25 := by
  apply box_card (D := 2) (r := 2) (fun x : Torus n => ![x.1,x.2]) _
  · intro x hx y hy j
    have hx' := (Finset.mem_filter.mp hx).2.1
    have hy' := (Finset.mem_filter.mp hy).2.1
    rw [torus_symm] at hx'
    have he : torusDist x y ≤ 2 := (torus_triangle x i y).trans (Nat.add_le_add hx' hy')
    fin_cases j
    · exact (max_le_iff.mp he).1
    · exact (max_le_iff.mp he).2
  · intro x y h
    exact Prod.ext (congrFun h 0) (congrFun h 1)

theorem chunk_cover (g : Mesh L n h) (hh : 0 < h) (b : Bool) (i : Torus n) :
    Cover 59 (chunk g b i) :=
  cover_union (cover_vertex g hh _) (cover_all _ (incident_count _ _) (cover_cell _))

theorem in_chunk {i : Torus n} {x : Torus L} (hx : x ∈ chunk g b i) :
    x ∈ vertex g i ∨ ∃ j, torusDist i j ≤ 1 ∧ colour j = b ∧ x ∈ trimmed g j := by
  rcases Finset.mem_union.mp hx with h|h
  · exact Or.inl h
  obtain ⟨j,hj,hx⟩ := Finset.mem_biUnion.mp h
  exact Or.inr ⟨j,(Finset.mem_filter.mp hj).2.1,(Finset.mem_filter.mp hj).2.2,hx⟩

theorem chunk_dist {i : Torus n} {x : Torus L} (hx : x ∈ chunk g b i) :
    torusDist (corner g i) x ≤ 1800*h := by
  rcases in_chunk hx with h|⟨j,hj,_,hx⟩
  · exact (vertex_dist h).trans (by omega)
  have hd := (corner_dist g i j).2.trans (Nat.mul_le_mul_left _ hj)
  have h1 := cell_dist hx
  have h2 := torus_triangle (corner g i) (corner g j) x
  omega

theorem chunk_cell {i j : Torus n} {x y : Torus L}
    (hx : x ∈ chunk g b i) (hy : y ∈ trimmed g j) (hj : colour j = b)
    (hd : torusDist x y < 30*h) : torusDist i j ≤ 1 := by
  rcases in_chunk hx with hv|⟨k,hk,hc,hx⟩
  · exact vertex_cell hv hy hd
  have he : k = j := by
    by_contra hne
    exact hd.not_ge (trimmed_gap hx hy (hc.trans hj.symm) hne)
  rwa [← he]

theorem touch {i j : Torus n} {x y : Torus L}
    (hx : x ∈ chunk g b i) (hy : y ∈ chunk g b j)
    (hd : torusDist x y < 30*h) : torusDist i j ≤ 2 := by
  rcases in_chunk hy with hv|⟨k,hk,hc,hy⟩
  · rcases in_chunk hx with h|⟨k,hk,_,hx⟩
    · have he : i = j := by by_contra hne; exact hd.not_ge (vertex_gap h hv hne)
      rw [he,torus_refl]; decide
    · rw [torus_symm] at hd
      have he := vertex_cell hv hx hd
      rw [torus_symm] at he
      exact (torus_triangle i k j).trans (Nat.add_le_add hk he)
  · have he := chunk_cell hx hy hc hd
    rw [torus_symm] at hk
    exact (torus_triangle i k j).trans (Nat.add_le_add he hk)

def islandCap : ℕ := 3200000

theorem cluster_bound (g : Mesh L n h) (hh : 0 < h)
    {l f : Finset (Torus n)} (hl : sparse l) (hf : inBlock f)
    (b : Bool) {a : Torus n} (ha : a ∈ l ∪ f) :
    Island h islandCap (cluster g b (l ∪ f) a) := by
  have hn : 100 ∣ n := dvd_trans (by decide : 100 ∣ 200) g.even
  constructor
  · refine ⟨corner g a, ?_⟩
    intro y hy
    obtain ⟨i,hi,hy⟩ := Finset.mem_biUnion.mp hy
    have hd := forced_walk hn hl hf ha (Finset.mem_filter.mp hi).2
    have h1 := (corner_dist g a i).2.trans (Nat.mul_le_mul_left _ hd)
    have h2 := chunk_dist hy
    exact (torus_triangle _ (corner g i) _).trans (by unfold islandCap; omega)
  · obtain ⟨s,hs,ps,es⟩ := cover_all _ (component_size hn hl hf ha) (chunk_cover g hh b)
    exact ⟨s,hs.trans (by unfold islandCap; norm_num),ps,es⟩

theorem cluster_eq {l : Finset (Torus n)} {a c : Torus n} {x y : Torus L}
    (ha : a ∈ l) (hc : c ∈ l)
    (hx : x ∈ cluster g b l a) (hy : y ∈ cluster g b l c)
    (hd : torusDist x y < 30*h) : cluster g b l a = cluster g b l c := by
  obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨j,hj,hy⟩ := Finset.mem_biUnion.mp hy
  have hw : walk l a c :=
    ((Finset.mem_filter.mp hi).2.tail ⟨(Finset.mem_filter.mp hj).1,touch hx hy hd⟩).trans
      (walk_rev hc (Finset.mem_filter.mp hj).2)
  have he : component l a = component l c := by
    ext z
    simp only [component,Finset.mem_filter]
    exact and_congr_right fun _ => ⟨fun h => (walk_rev ha hw).trans h, fun h => hw.trans h⟩
  rw [cluster,he,cluster]

theorem loose_gap {l : Finset (Torus n)} {a c : Torus n} {x y : Torus L}
    (hc : c ∈ loose l b) (hx : x ∈ cluster g b l a) (hy : y ∈ trimmed g c) :
    30*h ≤ torusDist x y := by
  obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨he,hg⟩ := (Finset.mem_filter.mp hc).2
  exact le_of_not_gt fun hd =>
    (hg i (Finset.mem_filter.mp hi).1).not_ge (chunk_cell hx hy he hd)


def islands (g : Mesh L n h) (b : Bool) (l : Finset (Torus n)) :=
  l.image (cluster g b l) ∪ (loose l b).image (trimmed g)

theorem islands_eq (g : Mesh L n h) (b : Bool) (l : Finset (Torus n)) :
    (islands g b l).biUnion id = erased g b l := by
  ext x
  simp only [islands, Finset.mem_biUnion, id_eq, Finset.mem_union,Finset.mem_image]
  constructor
  · rintro ⟨s,(⟨a,ha,rfl⟩|⟨j,hj,rfl⟩),hx⟩
    · obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hx
      rcases in_chunk hx with hv|⟨j,_,hj,hx⟩
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨i,(Finset.mem_filter.mp hi).1,hv⟩)
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,hx⟩)
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2.1⟩,hx⟩)
  · have include_chunk (i) (hi : i ∈ l) (hc : x ∈ chunk g b i) :
        x ∈ cluster g b l i :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨hi,.refl⟩,hc⟩
    intro hx
    rcases Finset.mem_union.mp hx with ht|hv
    · obtain ⟨j,hj,hx⟩ := Finset.mem_biUnion.mp ht
      have he := (Finset.mem_filter.mp hj).2
      by_cases hc : ∀ i ∈ l, 1 < torusDist i j
      · exact ⟨_,Or.inr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,hc⟩,rfl⟩,hx⟩
      push Not at hc
      obtain ⟨i,hi,hd⟩ := hc
      exact ⟨_,Or.inl ⟨i,hi,rfl⟩,include_chunk i hi (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd,he⟩,hx⟩))⟩
    · obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hv
      exact ⟨_,Or.inl ⟨i,hi,rfl⟩,include_chunk i hi (Finset.mem_union_left _ hx)⟩

theorem island_gap {l : Finset (Torus n)} {s t : Finset (Torus L)}
    (hs : s ∈ islands g b l) (ht : t ∈ islands g b l) (hne : s ≠ t)
    {x y : Torus L} (hx : x ∈ s) (hy : y ∈ t) : 30*h ≤ torusDist x y := by
  simp only [islands,Finset.mem_union,Finset.mem_image] at hs ht
  rcases hs with ⟨a,ha,rfl⟩|⟨a,ha,rfl⟩ <;> rcases ht with ⟨c,hc,rfl⟩|⟨c,hc,rfl⟩
  · exact le_of_not_gt (fun hd => hne (cluster_eq ha hc hx hy hd))
  · exact loose_gap hc hx hy
  · rw [torus_symm]; exact loose_gap ha hy hx
  · exact trimmed_gap hx hy ((Finset.mem_filter.mp ha).2.1.trans
      (Finset.mem_filter.mp hc).2.1.symm) (fun he => hne (congrArg _ he))

theorem spacing (g : Mesh L n h) (hh : 0 < h) (b : Bool)
    {l f : Finset (Torus n)} (hl : sparse l) (hf : inBlock f) :
    Pattern h islandCap (erased g b (l ∪ f)) := by
  refine ⟨islands g b (l ∪ f),?_,fun _ hs _ ht ne _ hx _ hy => island_gap hs ht ne hx hy,
    islands_eq ..⟩
  intro s hs
  simp only [islands,Finset.mem_union,Finset.mem_image] at hs
  rcases hs with ⟨a,ha,rfl⟩|⟨j,_,rfl⟩
  · exact cluster_bound g hh hl hf b (Finset.mem_union.mpr ha)
  · obtain ⟨s,hs,ps,es⟩ := cover_cell g j
    exact ⟨⟨corner g j,fun _ hx => (cell_dist hx).trans (by unfold islandCap; omega)⟩,
      s,hs.trans (by decide),ps,es⟩

end TwoD.J
