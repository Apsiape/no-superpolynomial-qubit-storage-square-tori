import LaneX.Axes
import LaneX.Address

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

set_option maxHeartbeats 1000000
variable {i : Torus n} {j : Fin F.count} {x : Torus L}

theorem angular_near (hs : Sheet d₀ r J z F) (hh : 0 < h) (hr : ⌈r⌉₊ ≤ h)
    (ha : angularList g F i j) (hx : x ∈ F.supp j) :
    offset (torusDist (corner g i) x) (40*h) ≤ ⌈r⌉₊ ∨ side (corner g i) x ≤ ⌈r⌉₊ := by
  by_contra! hn
  apply ha.2
  have h₀ := ha.1.2 hx
  have h₁ := vertex_dist h₀
  have h₂ := g.hor.len i.1
  have h₃ := g.hor.ends i.1
  unfold offset at hn
  by_cases he : torusDist (corner g i) x < 40*h
  · left
    rw [central_eq hh]
    refine ⟨ha.1.1,fun y hy => patch_in ?_⟩
    have hd := TwoD.B.torus_triangle (corner g i) x y
    have ht := sheet_dist hs hx hy
    omega
  · right
    refine ⟨colour (cell g i x),ha.1.1,?_⟩
    intro y hy
    have hv := ha.1.2 hy
    have ht := sheet_dist hs hx hy
    have hq := quadrant_stable hn.2 ht (by omega)
    have hc : cell g i x = cell g i y := by unfold cell; rw [hq]
    refine Finset.mem_inter.mpr ⟨hv,(cell_tape hh hv _).mpr ⟨congrArg colour hc.symm,?_⟩⟩
    intro h'
    obtain ⟨hx₁,hx₂⟩ := (Finset.mem_filter.mp h').2
    have hu : torusDist (corner g i) y ≤ 40*h := max_le (near_axis hx₁) (near_axis hx₂)
    have hd := TwoD.B.torus_triangle (corner g i) y x
    rw [TwoD.B.torus_symm y x] at hd
    omega

theorem perimeter_near (hs : Sheet d₀ r J z F)
    (hc : crosses (vertex g i) (F.supp j)) (hx : x ∈ F.supp j) :
    offset (torusDist (corner g i) x) (80*h) ≤ ⌈r⌉₊ := by
  obtain ⟨⟨a,ha,ha'⟩,he⟩ := hc
  obtain ⟨b,hb,hb'⟩ := Finset.not_subset.mp he
  have hm : 80*h ≤ torusDist (corner g i) b := le_of_not_gt (fun h => hb' (patch_in h))
  have h₁ := vertex_dist ha'
  have h₂ := TwoD.B.torus_triangle (corner g i) a x
  have h₃ := TwoD.B.torus_triangle (corner g i) x b
  have h₄ := sheet_dist hs ha hx
  have h₅ := sheet_dist hs hx hb
  unfold offset
  omega

end TwoD.X
