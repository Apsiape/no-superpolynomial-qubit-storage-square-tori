import LaneX.Slices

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


set_option maxHeartbeats 640000
variable {i : Torus n} {b : Bool} {f : TwoD.J.Frame e n} {u k : ℕ}

theorem mid_vertex (hh : 0 < h) (hu : u ≤ 66*h) (hk : k ≤ h) (g : Mesh L n h)
    (f : TwoD.J.Frame e n) (i : Torus n) (b : Bool) :
    middle (chart g f i) u k b ⊆ vertex g i := by
  intro x hx
  have ht := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
  change 100*offset (torusDist (corner g i) x) u ≤ 1*(100*k+side (corner g i) x) at ht
  unfold offset at ht
  have hd := d_le_R (corner g i) x
  exact patch_in (by omega)

theorem bank_vertex (hh : 0 < h) (hu : u ≤ 66*h) (g : Mesh L n h) (f : TwoD.J.Frame e n)
    (i : Torus n) : bank (chart g f i) u true ⊆ vertex g i := by
  intro x hx
  have ht : torusDist (corner g i) x < u := of_decide_eq_true (Finset.mem_filter.mp hx).2
  exact patch_in (by omega)

theorem central_bank (hh : 0 < h) (hu : 54*h ≤ u) (g : Mesh L n h) (f : TwoD.J.Frame e n)
    (i : Torus n) : centralSites g i ⊆ bank (chart g f i) u true := by
  intro x hx
  have hv := (Finset.mem_sdiff.mp hx).1
  rw [central_eq hh] at hx
  obtain ⟨h₁,h₂⟩ := (Finset.mem_filter.mp hx).2
  have ht : torusDist (corner g i) x ≤ 40*h := max_le (near_axis h₁) (near_axis h₂)
  exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hv,decide_eq_true
    (show torusDist (corner g i) x < u by omega)⟩

def zoneA (g : Mesh L n h) (f : TwoD.J.Frame e n) (i : Torus n) (b : Bool) (u k : ℕ) :=
  ribbon (chart g f i) u k (shorter h u) (sector g i (!b))
def zoneB (g : Mesh L n h) (f : TwoD.J.Frame e n) (i : Torus n) (b : Bool) (u k : ℕ) :=
  ribbon (chart g f i) u k false (sector g i b)

theorem band_eq (hh : 0 < h) (hu : u ≤ 66*h) (hk : k ≤ h) (g : Mesh L n h)
    (f : TwoD.J.Frame e n) (i : Torus n) (b : Bool) :
    bandSites g f i b u k = zoneA g f i b u k ∪ zoneB g f i b u k := by
  have he (c t : Bool) : ribbon (chart g f i) u k c (sector g i t) =
      middle (chart g f i) u k c ∩ tape g t := by
    rw [ribbon_eq,sector,← Finset.inter_assoc,Finset.inter_eq_left.mpr (mid_vertex hh hu hk ..)]
  rw [zoneA,zoneB,he,he]; rfl

theorem band_vertex (hh : 0 < h) (hu : u ≤ 66*h) (hk : k ≤ h) (g : Mesh L n h)
    (f : TwoD.J.Frame e n) (i : Torus n) (b : Bool) :
    bandSites g f i b u k ⊆ vertex g i := by
  rw [band_eq hh hu hk]
  exact Finset.union_subset ((piece_inside ..).trans Finset.inter_subset_left)
    ((piece_inside ..).trans Finset.inter_subset_left)

theorem parity_flip (hn : 200 ∣ n) (i : Fin n) (m : ℕ) :
    (i.val+m)%2 = 0 ↔ ¬ ((prev i).val+m)%2 = 0 := by
  obtain ⟨q,hq⟩ := hn
  simp only [prev]
  split <;> omega

theorem parity_fst (hn : 200 ∣ n) (i j : Fin n) (x y : Bool)
    (he : colour (cellBefore i x,j) = colour (cellBefore i y,j)) : x = y := by
  have ht := parity_flip hn i j.val
  cases x <;> cases y <;> simp [colour,cellBefore,ht] at he ⊢ <;> omega

theorem parity_snd (hn : 200 ∣ n) (i j : Fin n) (x y : Bool)
    (he : colour (i,cellBefore j x) = colour (i,cellBefore j y)) : x = y := by
  apply parity_fst hn j i
  simpa only [colour,Nat.add_comm] using he

theorem same_quadrant (hh : 0 < h) (hs : Sheet d₀ r J z F) (hr : ⌈r⌉₊ ≤ h)
    {p : Fin F.count} (ht : F.supp p ⊆ sector g i b)
    {x y : Torus L} (hx : x ∈ F.supp p) (hy : y ∈ F.supp p) :
    quadrant (corner g i) x = quadrant (corner g i) y := by
  obtain ⟨hx₁,hx₂⟩ := Finset.mem_inter.mp (ht hx)
  obtain ⟨hy₁,hy₂⟩ := Finset.mem_inter.mp (ht hy)
  obtain ⟨hc,ho⟩ := (cell_tape hh hx₁ b).mp hx₂
  have he := hc.trans ((cell_tape hh hy₁ b).mp hy₂).1.symm
  have ht : 40*h ≤ torusDist (corner g i) x := le_of_not_gt (fun h => ho (patch_in h))
  have hb := vertex_dist hx₁
  have hv := g.hor.len i.1
  have hw := g.hor.ends i.1
  have hd := sheet_dist hs hx hy
  unfold torusDist at ht hb hd
  unfold cell at he
  rcases le_max_iff.mp ht with h₁|h₂
  · have eq : (quadrant (corner g i) x).1 = (quadrant (corner g i) y).1 :=
      sign_stable _ _ _ ⌈r⌉₊ (by omega) (by omega) (by omega)
    rw [eq] at he
    exact Prod.ext eq (parity_snd g.even _ _ _ _ he)
  · have eq : (quadrant (corner g i) x).2 = (quadrant (corner g i) y).2 :=
      sign_stable _ _ _ ⌈r⌉₊ (by omega) (by omega) (by omega)
    rw [eq] at he
    exact Prod.ext (parity_fst g.even _ _ _ _ he) eq

end TwoD.X
