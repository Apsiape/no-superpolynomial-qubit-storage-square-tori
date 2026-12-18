import LaneD.SectorCuts
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.B TwoD.X
open TwoD.J (Mesh vertex volume)
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {F : Interaction e}
variable {d₀ z : ℕ} {r J β C q y : ℝ}

open TwoD.J (corner offset vertex_dist)
def rayCount (r : ℝ) (z : ℕ) :=
  (8*(2*⌈r⌉₊+1)*81 + 8*81*(⌈r⌉₊+1))*z

theorem ray_count (hs : Sheet d₀ r J z F) (hh : 0 < h) (hr : ⌈r⌉₊ ≤ h)
    (g : Mesh L n h) (i : Torus n) :
    (Finset.univ.filter (angularList g F i)).card ≤ rayCount r z * h := by
  let o := corner g i
  let s := (vertex g i).filter fun x => offset (torusDist o x) (40*h) ≤ ⌈r⌉₊
  let t := (vertex g i).filter fun x => side o x ≤ ⌈r⌉₊
  have h1 : s.card ≤ 8*(2*⌈r⌉₊+1)*(81*h) := by
    apply (polar_count (s := s) (o := o) (R := Finset.Icc (40*h-⌈r⌉₊) (40*h+⌈r⌉₊))
      (T := Finset.range (81*h)) ?_).trans
    · rw [Nat.card_Icc,Finset.card_range]
      gcongr; omega
    intro x hx
    obtain ⟨hx,hle⟩ := Finset.mem_filter.mp hx
    have h₁ : torusDist o x ≤ 80*h := vertex_dist hx
    have h₂ := d_le_R o x
    rw [Finset.mem_Icc,Finset.mem_range]
    unfold offset at hle
    omega
  have h2 : t.card ≤ 8*(81*h)*(⌈r⌉₊+1) := by
    apply (polar_count (s := t) (o := o) (R := Finset.range (81*h))
      (T := Finset.range (⌈r⌉₊+1)) ?_).trans
    · rw [Finset.card_range,Finset.card_range]
    intro x hx
    obtain ⟨hx,hle⟩ := Finset.mem_filter.mp hx
    have h₁ : torusDist o x ≤ 80*h := vertex_dist hx
    rw [Finset.mem_range,Finset.mem_range]
    omega
  have hu := (Finset.card_union_le s t).trans (Nat.add_le_add h1 h2)
  refine (touches_bound hs (s := s ∪ t) ?_).trans
    ((Nat.mul_le_mul_right z hu).trans_eq (by unfold rayCount; ring))
  intro j hj
  have ha := (Finset.mem_filter.mp hj).2
  obtain ⟨x,hx⟩ := ha.1.1
  refine ⟨x,hx,Finset.mem_union.mpr ?_⟩
  rcases angular_near hs hh hr ha hx with h|h
  · exact Or.inl (Finset.mem_filter.mpr ⟨ha.1.2 hx,h⟩)
  · exact Or.inr (Finset.mem_filter.mpr ⟨ha.1.2 hx,h⟩)

def gateCount (r : ℝ) (z : ℕ) := rayCount r z + 8*(⌈r⌉₊+1)*81*z

theorem gate_count (hs : Sheet d₀ r J z F) (hh : 0 < h) (hr : ⌈r⌉₊ ≤ h)
    (g : Mesh L n h) (i : Torus n) : (pullSet g F i).card ≤ gateCount r z * h := by
  rw [gateCount,add_mul]
  exact (Finset.card_union_le ..).trans (Nat.add_le_add (ray_count hs hh hr g i)
    (perimeter_count hs hh g i))

theorem gate_cover (hh : 0 < h) (hl : 161*h ≤ L) (g : Mesh L n h) (i : Torus n) :
    ∃ o : Torus L, vertex g i ⊆ sq o (161*h) := by
  let x := corner g i
  let w := 80*h
  have hw : 2*w+1 ≤ 161*h := by unfold w; omega
  obtain ⟨u,hu⟩ := coast_origin x.1 w (hw.trans hl)
  obtain ⟨v,hv⟩ := coast_origin x.2 w (hw.trans hl)
  refine ⟨(u,v),fun y hy => in_sq.mpr ?_⟩
  have hx : torusDist x y ≤ w := vertex_dist hy
  have h₁ := (forward_near (le_trans (le_max_left _ _) hx) hu.ge
    (by omega)).1
  have h₂ := (forward_near (le_trans (le_max_right _ _) hx) hv.ge
    (by omega)).1
  change forward u y.1 < _ ∧ forward v y.2 < _
  change forward u y.1 ≤ forward u x.1+w at h₁
  change forward v y.2 ≤ forward v x.2+w at h₂
  omega

end TwoD.D
