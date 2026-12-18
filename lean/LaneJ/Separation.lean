import LaneJ.Inputs
import LaneJ.Blocks

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {L n h : ℕ} {u : Lines L n h} {g : Mesh L n h}
set_option maxHeartbeats 800000

theorem cycle_swap (x y : Fin L) : cycleDist x y = cycleDist y x := by
  simp only [cycleDist,add_comm]

theorem here_pt (u : Lines L n h) (hh : 0 < h) (i : Fin n) : here u i (u.pt i) :=
  ⟨le_rfl,by have := u.len i; omega⟩

theorem here_dist {x : Fin L} {i : Fin n} (hx : here u i x) :
    cycleDist (u.pt i) x ≤ 900*h := by
  have := u.len i
  simp only [here,cycleDist] at *
  omega

theorem slot_lt {x y : Fin L} {i j : Fin n} (hx : here u i x) (hy : here u j y)
    (hi : i.val < j.val) (hd : cycleDist x y < 600*h) : cycleDist i j ≤ 1 := by
  by_contra! hc
  simp only [cycleDist,here] at *
  have ha := u.span _ _ hi
  have hb := u.margin i
  have he := u.margin j
  have hf : 600*h ≤ 600*h*(j.val-i.val-1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hq : 600*h ≤ 600*h*i.val + 600*h*(n-1-j.val) := by
    rw [← Nat.mul_add]
    exact Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem slot_close {x y : Fin L} {i j : Fin n} (hx : here u i x) (hy : here u j y)
    (hd : cycleDist x y < 600*h) : cycleDist i j ≤ 1 := by
  rcases lt_trichotomy i.val j.val with hi|hi|hi
  · exact slot_lt hx hy hi hd
  · rw [Fin.ext hi]; simp [cycleDist]
  · rw [cycle_swap]; rw [cycle_swap] at hd; exact slot_lt hy hx hi hd

theorem inner_slot {x y : Fin L} {i j : Fin n} (hx : inside u i x) (hy : here u j y)
    (hd : cycleDist x y < 40*h) : i = j := by
  apply Fin.ext
  have hi := u.ends i
  have hj := u.ends j
  simp only [inside,here,cycleDist] at *
  rcases lt_trichotomy i.val j.val with he|he|he
  · have := u.span _ _ he; omega
  · exact he
  · have := u.span _ _ he; omega

theorem colour_close {i j : Torus n} (hn : 200 ∣ n) (he : colour i = colour j)
    (hd : torusDist i j ≤ 1) (hi : i.1 = j.1 ∨ i.2 = j.2) : i = j := by
  obtain ⟨a,ha⟩ := hn
  simp only [colour, decide_eq_decide] at he
  simp only [torusDist,cycleDist] at hd
  simp only [Prod.ext_iff,Fin.ext_iff] at hi ⊢
  omega

theorem trimmed_gap {i j : Torus n} {x y : Torus L}
    (hx : x ∈ trimmed g i) (hy : y ∈ trimmed g j) (he : colour i = colour j)
    (hne : i ≠ j) : 30*h ≤ torusDist x y := by
  by_contra! hd
  obtain ⟨hx1,hx2,hx3⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨hy1,hy2,_⟩ := (Finset.mem_filter.mp hy).2
  have ⟨ha,hb⟩ := max_lt_iff.mp hd
  apply hne
  apply colour_close g.even he (max_le (slot_close hx1 hy1 (by omega)) (slot_close hx2 hy2 (by omega)))
  exact hx3.imp (fun h => inner_slot h hy1 (by omega)) (fun h => inner_slot h hy2 (by omega))

theorem near_axis {x y : Fin L} {r : ℕ} (hx : axisPatch x r y) : cycleDist x y ≤ r := by
  unfold axisPatch at hx
  rcases hx with hx|hx
  · rw [(forward_dist _ _).2]; exact (min_le_left _ _).trans hx.le
  · rw [cycle_swap,(forward_dist _ _).2]; exact (min_le_left _ _).trans hx

theorem vertex_dist {i : Torus n} {x : Torus L} (hx : x ∈ vertex g i) :
    torusDist (corner g i) x ≤ 80*h := by
  obtain ⟨hx1,hx2⟩ := (Finset.mem_filter.mp hx).2
  exact max_le (near_axis hx1) (near_axis hx2)

theorem cell_dist {i : Torus n} {x : Torus L} (hx : x ∈ trimmed g i) :
    torusDist (corner g i) x ≤ 900*h := by
  obtain ⟨hx1,hx2,_⟩ := (Finset.mem_filter.mp hx).2
  exact max_le (here_dist hx1) (here_dist hx2)

theorem corner_dist (g : Mesh L n h) (i j : Torus n) :
    600*h*torusDist i j ≤ torusDist (corner g i) (corner g j) ∧
    torusDist (corner g i) (corner g j) ≤ 900*h*torusDist i j := by
  simp only [corner,torusDist]
  have a := g.hor.dist i.1 j.1
  have b := g.ver.dist i.2 j.2
  constructor
  · rcases le_total (cycleDist i.1 j.1) (cycleDist i.2 j.2) with h'|h'
    · rw [max_eq_right h']; exact b.1.trans (le_max_right ..)
    · rw [max_eq_left h']; exact a.1.trans (le_max_left ..)
  · exact max_le (a.2.trans (Nat.mul_le_mul_left _ (le_max_left ..)))
      (b.2.trans (Nat.mul_le_mul_left _ (le_max_right ..)))

theorem vertex_gap {i j : Torus n} {x y : Torus L}
    (hx : x ∈ vertex g i) (hy : y ∈ vertex g j) (hne : i ≠ j) :
    30*h ≤ torusDist x y := by
  have hi : 0 < torusDist i j := by
    simp only [torusDist,cycleDist]
    rw [Ne,Prod.ext_iff,Fin.ext_iff,Fin.ext_iff] at hne
    omega
  have hd := (Nat.le_mul_of_pos_right (600*h) hi).trans (corner_dist g i j).1
  have ha := torus_triangle (corner g i) x (corner g j)
  have hb := torus_triangle x y (corner g j)
  rw [torus_symm y] at hb
  have := vertex_dist hx
  have := vertex_dist hy
  omega

theorem vertex_cell {i j : Torus n} {x y : Torus L}
    (hx : x ∈ vertex g i) (hy : y ∈ trimmed g j) (hd : torusDist x y < 30*h) :
    torusDist i j ≤ 1 := by
  have hh : 0 < h := by omega
  have h0 := torus_triangle (corner g i) x y
  have h1 := vertex_dist hx
  have ⟨ha,hb⟩ := max_le_iff.mp h0
  obtain ⟨hy1,hy2,_⟩ := (Finset.mem_filter.mp hy).2
  exact max_le (slot_close (here_pt g.hor hh _) hy1 (ha.trans_lt (by omega)))
    (slot_close (here_pt g.ver hh _) hy2 (hb.trans_lt (by omega)))

end TwoD.J
