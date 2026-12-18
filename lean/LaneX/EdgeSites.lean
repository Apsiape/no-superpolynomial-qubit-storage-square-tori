import LaneX.Organize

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

set_option maxHeartbeats 1700000
variable {a : Axes S} {u k w : ℕ} {b : Bool} {x y : S}

def edgeTag (h u k : ℕ) (b : Bool) (z : Address) := edge h u k z.2 b z.1

theorem in_middle (hx : x ∈ a.active) :
    x ∈ middle a u k b ↔
      100*offset (a.R x) u ≤ 100*k+a.d x ∧ (b = false ∨ k ≤ a.d x) := by
  simp only [TwoD.J.middle,slab,Finset.mem_filter,hx,true_and,one_mul]

theorem edge_long {h u k R D w : ℕ}
    (hi : 100*offset R u ≤ 100*k+D) (ho : 100*k+D ≤ 100*offset R u+101*w) :
    ∃ e : Track, longSide e ∧ offset R (radial h u k D e) ≤ 5*w+20 := by
  unfold offset at *
  by_cases hu : R < u
  · refine ⟨.low,Or.inl rfl,?_⟩
    simp only [radial,edgeWidth]
    omega
  · refine ⟨.high,Or.inr rfl,?_⟩
    simp only [radial,edgeWidth]
    omega

theorem edge_middle (hk : w < k) (hx : x ∈ middle a u k b)
    (hy : y ∉ middle a u k b) (ha : y ∈ a.active) (hd : a.d x ≤ 80*h)
    (h₁ : offset (a.R y) (a.R x) ≤ w) (h₂ : offset (a.d y) (a.d x) ≤ w) :
    ∃ z, edgeTag h u k b z ∧ locatedAt a h u k (5*w+20) z x := by
  have hx' := (in_middle (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).mp hx
  have hy' := mt (in_middle ha).mpr hy
  by_cases he : b = false ∨ k ≤ a.d y
  · have hg : 100*k+a.d x ≤ 100*offset (a.R x) u+101*w := by
      have := mt (fun h => And.intro h he) hy'
      unfold offset at *
      omega
    obtain ⟨e,he,hg⟩ := edge_long (h := h) hx'.1 hg
    have h' : b = true → k ≤ a.d x := fun hb =>
      hx'.2.resolve_left (by rw [hb]; decide)
    refine ⟨(e,a.d x),?_,?_⟩
    · rcases he with rfl|rfl <;> exact ⟨hd,h'⟩
    · refine ⟨hg,?_⟩
      rcases he with rfl|rfl <;> simp [offset,transverse]
  · push Not at he
    have hb : b = true := Bool.eq_true_of_not_eq_false he.1
    have h₃ := hx'.2.resolve_left he.1
    refine ⟨(.link,a.R x),⟨hb,?_⟩,?_⟩
    · unfold offset at *
      omega
    · simp only [locatedAt,transverse,radial,offset]
      unfold offset at h₂
      constructor <;> omega

theorem edge_direct (hk : w < k) (hx : x ∉ middle a u k b)
    (ha : x ∈ a.active) (h₁ : offset (a.R x) u ≤ w) (h : ℕ) :
    ∃ z, edgeTag h u k b z ∧ locatedAt a h u k (5*w+20) z x := by
  have ht : ¬(b = false ∨ k ≤ a.d x) := fun hm => hx ((in_middle ha).mpr ⟨by omega,hm⟩)
  push Not at ht
  refine ⟨(.direct,a.d x),⟨Bool.eq_true_of_not_eq_false ht.1,ht.2.le⟩,?_⟩
  simp only [locatedAt,radial,transverse]
  unfold offset at *
  constructor <;> omega

def zoneId (a : Axes S) (u k : ℕ) (b : Bool) (x : S) : Option Bool :=
  if x ∈ middle a u k b then none else some (decide (a.R x < u))

theorem edge_zone (hk : w < k) (hx : x ∈ a.active) (hy : y ∈ a.active)
    (hd : a.d x ≤ 80*h) (hd' : a.d y ≤ 80*h)
    (h₁ : offset (a.R y) (a.R x) ≤ w) (h₂ : offset (a.d y) (a.d x) ≤ w)
    (hne : zoneId a u k b x ≠ zoneId a u k b y) :
    ∃ v, (v = x ∨ v = y) ∧ ∃ z, edgeTag h u k b z ∧ locatedAt a h u k (5*w+20) z v := by
  by_cases hxm : x ∈ middle a u k b
  · have hym : y ∉ middle a u k b := fun h' => hne (by simp [zoneId,hxm,h'])
    exact ⟨x,Or.inl rfl,edge_middle hk hxm hym hy hd h₁ h₂⟩
  by_cases hym : y ∈ middle a u k b
  · exact ⟨y,Or.inr rfl,edge_middle hk hym hxm hx hd'
      (by unfold offset at *; omega) (by unfold offset at *; omega)⟩
  refine ⟨x,Or.inl rfl,edge_direct hk hxm hx ?_ h⟩
  simp only [zoneId,ite_eq_right hxm,ite_eq_right hym,ne_eq,Option.some.injEq,decide_eq_decide] at hne
  unfold offset at *
  omega

end TwoD.X
