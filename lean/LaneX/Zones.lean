import LaneX.EdgeSites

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
variable {i : Torus n} {f : TwoD.J.Frame e n}
variable {a : Axes (Torus L)} {u k : ℕ} {b : Bool} {s : Finset (Torus L)}

def oneZone (a : Axes S) (u k : ℕ) (b : Bool) (q : Finset S) :=
  ∀ x ∈ q, ∀ y ∈ q, zoneId a u k b x = zoneId a u k b y

def zoneStart (F : Interaction e) (a : Axes (Torus L)) (u k : ℕ)
    (b : Bool) (s : Finset (Torus L)) :=
  part F (fun j => confinedTerm s (F.supp j) ∧ oneZone a u k b (F.supp j))

def zoneList (F : Interaction e) (a : Axes (Torus L)) (u k : ℕ)
    (b : Bool) (s : Finset (Torus L)) (j : Fin F.count) :=
  confinedTerm s (F.supp j) ∧ ¬oneZone a u k b (F.supp j)

def zoneEnd (F : Interaction e) (a : Axes (Torus L)) (u k : ℕ)
    (b : Bool) (s : Finset (Torus L)) :=
  part F (zoneList F a u k b s)

theorem zone_cut (F : Interaction e) (a : Axes (Torus L)) (u k : ℕ)
    (b : Bool) (s : Finset (Torus L)) :
    ListCut F (zoneStart F a u k b s) (zoneEnd F a u k b s) (zoneList F a u k b s) :=
  ⟨rfl,fun _ h => h.1.1,_,rfl,fun _ h h' => h'.2 h.2⟩

theorem zone_sum (F : Interaction e) (a : Axes (Torus L)) (u k : ℕ)
    (b : Bool) (s : Finset (Torus L)) :
    zoneStart F a u k b s + zoneEnd F a u k b s = insideH F s := by
  unfold zoneStart zoneEnd insideH part
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hz : oneZone a u k b (F.supp j) <;> simp [zoneList,hz,confinedTerm]

theorem zone_positions (hs : Sheet d₀ r J z F) (hk : ⌈r⌉₊ < k) (ht : s ⊆ vertex g i)
    (f : TwoD.J.Frame e n) (u : ℕ) (b : Bool) :
    ∃ l, Tagged (zoneList F (chart g f i) u k b s) l (edgeTag h u k b) ∧
      Positioned (chart g f i) h u k (slack r) F (zoneList F (chart g f i) u k b s) l := by
  apply choose_locations hs
  intro j hj
  have hn := hj.2
  unfold oneZone at hn
  push Not at hn
  obtain ⟨x,hx,y,hy,hne⟩ := hn
  have hx' := ht (hj.1.2 hx)
  have hy' := ht (hj.1.2 hy)
  have hd := sheet_dist hs hx hy
  obtain ⟨h₁,h₂⟩ := axes_lipschitz g f i x y
  obtain ⟨v,hv,ha⟩ := edge_zone hk (a := chart g f i) (Finset.mem_union_left _ hx')
    (Finset.mem_union_left _ hy') ((d_le_R _ _).trans (vertex_dist hx'))
    ((d_le_R _ _).trans (vertex_dist hy')) (h₁.trans hd) (h₂.trans hd) hne
  exact ⟨v,by rcases hv with rfl|rfl <;> assumption,ha⟩

def zoneG (F : Interaction e) (a : Axes (Torus L)) (u k : ℕ)
    (b : Bool) (s : Finset (Torus L)) := boltz (1/2) (zoneStart F a u k b s)

def zoneU (F : Interaction e) (a : Axes (Torus L)) (u k : ℕ)
    (b : Bool) (s : Finset (Torus L)) :=
  spin (zoneStart F a u k b s) (zoneEnd F a u k b s)

def zoneF (F : Interaction e) (a : Axes (Torus L)) (u k : ℕ)
    (b : Bool) (s : Finset (Torus L)) :=
  restore (zoneStart F a u k b s) (zoneEnd F a u k b s)

theorem zone_tables (hs : Sheet d₀ r J z F) (hk : ⌈r⌉₊ < k) (ht : s ⊆ vertex g i)
    (f : TwoD.J.Frame e n) (u : ℕ) (b : Bool) :
    let a := chart g f i
    let tag := edgeTag h u k b
    let E := rateFun d₀ r J z
    (∃ W, Organized a h u k E tag (zoneU F a u k b s) W ∧ Skew W) ∧
    (∃ W, Organized a h u k E tag (zoneF F a u k b s) W ∧ Within s W) := by
  obtain ⟨l,h₁,h₂⟩ := zone_positions hs hk ht f u b
  have hl := zone_cut F (chart g f i) u k b s
  have h₃ : Supported e s (zoneStart F (chart g f i) u k b s) :=
    part_local F fun _ hj => hj.1.2
  have h₄ : Supported e s (zoneEnd F (chart g f i) u k b s) :=
    part_local F fun _ hj => hj.1.2
  have h₅ : s ⊆ (chart g f i).active := ht.trans Finset.subset_union_left
  exact ⟨spin_organized hs hl h₁ h₂ h₃ h₄ h₅,filter_organized hs hl h₁ h₂ h₃ h₄ h₅⟩

theorem zone_half (F : Interaction e) (a : Axes (Torus L)) (u k : ℕ)
    (b : Bool) (s : Finset (Torus L)) :
    boltz (1/2) (insideH F s) = zoneU F a u k b s * zoneG F a u k b s * zoneF F a u k b s := by
  have h₁ := list_herm (zone_cut F a u k b s)
  rw [← zone_sum F a u k b s]
  exact restore_half h₁.1 h₁.2

theorem zone_rotation (F : Interaction e) (a : Axes (Torus L)) (u k : ℕ)
    (b : Bool) (s : Finset (Torus L)) : rotation (zoneU F a u k b s) := by
  have h₁ := list_herm (zone_cut F a u k b s)
  have h₂ := spin_unitary h₁.1 h₁.2
  exact ⟨h₂.2,h₂.1⟩

end TwoD.X
