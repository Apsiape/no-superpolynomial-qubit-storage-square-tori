import LaneX.Sectors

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

set_option maxHeartbeats 1800000

def prev (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then n-1 else i.val-1,by split <;> omega⟩

def cellBefore (i : Fin n) (b : Bool) := if b then i else prev i

def toRight (a x : Fin L) := decide (forward a x ≤ forward x a)

theorem right_iff (a x : Fin L) : toRight a x = true ↔ forward a x ≤ forward x a :=
  ⟨fun h => of_decide_eq_true h,fun h => decide_eq_true h⟩

theorem stops_before (u : Lines L n h) (i : Fin n) :
    u.stop (prev i) = if i.val = 0 then L else (u.pt i).val := by
  split
  · next hi =>
    apply u.last
    simp only [prev,hi,ite_true]
    omega
  · next hi =>
    apply u.follows
    simp only [prev,ite_eq_right hi]
    omega

theorem located_axis (u : Lines L n h) (hh : 0 < h) (i : Fin n) (x : Fin L)
    (hx : axisPatch (u.pt i) (80*h) x) :
    let j := cellBefore i (toRight (u.pt i) x)
    here u j x ∧ (inside u j x ↔ ¬axisPatch (u.pt i) (40*h) x) := by
  have h₁ := u.len i
  have h₂ := u.ends i
  have h₃ := u.len (prev i)
  have h₄ := stops_before u i
  by_cases hi : i.val = 0
  · have h₅ := u.first i hi
    rw [ite_eq_left hi] at h₄
    simp only [cellBefore,right_iff,here,TwoD.J.inside,axisPatch,forward,h₅] at hx ⊢
    split_ifs at hx ⊢ <;> omega
  · rw [ite_eq_right hi] at h₄
    simp only [cellBefore,right_iff,here,TwoD.J.inside,axisPatch,forward] at hx ⊢

    split_ifs at hx ⊢ <;> omega

def cell (g : Mesh L n h) (i : Torus n) (x : Torus L) :=
  (cellBefore i.1 (quadrant (corner g i) x).1,cellBefore i.2 (quadrant (corner g i) x).2)

theorem cell_tape (hh : 0 < h) {i : Torus n} {x : Torus L}
    (hx : x ∈ vertex g i) (b : Bool) :
    x ∈ tape g b ↔ colour (cell g i x) = b ∧ x ∉ centre g i := by
  obtain ⟨hx₁,hx₂⟩ := (Finset.mem_filter.mp hx).2
  have ⟨h₁,h₁'⟩ := located_axis g.hor hh i.1 x.1 hx₁
  have ⟨h₂,h₂'⟩ := located_axis g.ver hh i.2 x.2 hx₂
  rw [tape_from_here (i := cell g i x) g h₁ h₂]
  apply and_congr_right
  intro _
  change (inside g.hor (cellBefore i.1 (toRight (g.hor.pt i.1) x.1)) x.1 ∨
    inside g.ver (cellBefore i.2 (toRight (g.ver.pt i.2) x.2)) x.2) ↔ _
  rw [h₁',h₂']
  simp only [centre,patchAt,Finset.mem_filter,Finset.mem_univ,true_and]
  tauto

theorem central_eq (hh : 0 < h) (g : Mesh L n h) (i : Torus n) :
    centralSites g i = centre g i := by
  ext x
  rw [centralSites,Finset.mem_sdiff,Finset.mem_union]
  constructor
  · rintro ⟨hx,hn⟩
    by_contra hc
    have ht := (cell_tape hh hx (colour (cell g i x))).mpr ⟨rfl,hc⟩
    cases he : colour (cell g i x) <;> rw [he] at ht <;> tauto
  · intro hx
    have hv : x ∈ vertex g i := by
      obtain ⟨ha,hb⟩ := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩ <;>
        unfold axisPatch at * <;> omega
    rw [cell_tape hh hv,cell_tape hh hv]
    exact ⟨hv,by tauto⟩

theorem sign_stable (o x y : Fin L) (d : ℕ)
    (h₁ : d < cycleDist o x) (h₂ : cycleDist x y ≤ d)
    (h₃ : 2*(cycleDist o x+d) < L) : toRight o x = toRight o y := by
  have ho := o.isLt
  have hx := x.isLt
  have hy := y.isLt
  apply Bool.eq_iff_iff.mpr
  rw [right_iff,right_iff]
  unfold forward
  rw [(forward_dist o x).2] at h₁ h₃
  rw [(forward_dist x y).2] at h₂
  unfold forward at h₁ h₂ h₃

  split_ifs at * <;> omega

theorem quadrant_stable {o x y : Torus L} {d : ℕ}
    (h₁ : d < side o x) (h₂ : torusDist x y ≤ d) (h₃ : 2*(torusDist o x+d) < L) :
    quadrant o x = quadrant o y := by
  unfold side at h₁
  unfold torusDist at h₂ h₃
  exact Prod.ext (sign_stable o.1 x.1 y.1 d (by omega) (by omega) (by omega))
    (sign_stable o.2 x.2 y.2 d (by omega) (by omega) (by omega))

end TwoD.X
