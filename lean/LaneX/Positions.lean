import LaneX.AngularSites
import LaneX.Collate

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

set_option maxHeartbeats 900000
variable {i : Torus n} {f : TwoD.J.Frame e n} {p : Fin F.count → Prop}
variable {u k w : ℕ} {a : Axes (Torus L)}

def slack (r : ℝ) := 6*⌈r⌉₊+20

def Tagged (p : Fin F.count → Prop) (l : Fin F.count → Address) (α : Address → Prop) :=
  ∀ j, p j → α (l j)

theorem choose_locations (hs : Sheet d₀ r J z F) (α : Address → Prop)
    (ht : ∀ j, p j → ∃ x ∈ F.supp j, ∃ a, α a ∧
      locatedAt (chart g f i) h u k (5*⌈r⌉₊+20) a x) :
    ∃ l, Tagged p l α ∧ Positioned (chart g f i) h u k (slack r) F p l := by
  have h₁ (j) : ∃ a, p j → α a ∧ ∀ x ∈ F.supp j,
      locatedAt (chart g f i) h u k (slack r) a x := by
    by_cases hp : p j
    · obtain ⟨x,hx,a,ha,hl⟩ := ht j hp
      refine ⟨a,fun _ => ⟨ha,fun y hy => ?_⟩⟩
      have he : slack r = 5*⌈r⌉₊+20+⌈r⌉₊ := by unfold slack; omega
      rw [he]
      exact locate_grow hl (sheet_dist hs hx hy)
    · exact ⟨(.ray,0),fun h => (hp h).elim⟩
  choose l hl using h₁
  exact ⟨l,fun j hj => (hl j hj).1,fun j hj => (hl j hj).2⟩

def baseTag (h : ℕ) (z : Address) := base h z.2 z.1

theorem d_le_R (a x : Torus L) : side a x ≤ torusDist a x :=
  (min_le_left ..).trans (le_max_left ..)

theorem angular_positions (hs : Sheet d₀ r J z F) (hh : 0 < h) (hr : ⌈r⌉₊ ≤ h)
    (g : Mesh L n h) (f : TwoD.J.Frame e n) (i : Torus n) (u k : ℕ) :
    ∃ l, Tagged (angularList g F i) l (baseTag h) ∧
      Positioned (chart g f i) h u k (slack r) F (angularList g F i) l := by
  apply choose_locations hs
  intro j hj
  obtain ⟨x,hx⟩ := hj.1.1
  have hm := vertex_dist (hj.1.2 hx)
  have hd := d_le_R (corner g i) x
  refine ⟨x,hx,?_⟩
  rcases angular_near hs hh hr hj hx with hn | hn
  · let b := min (side (corner g i) x) (40*h)
    refine ⟨(.rim,b),min_le_right ..,?_⟩
    change offset (torusDist (corner g i) x) (40*h) ≤ _ ∧ offset (side (corner g i) x) b ≤ _
    unfold b
    unfold offset at hn ⊢
    constructor <;> omega
  · refine ⟨(.ray,torusDist (corner g i) x),hm,?_⟩
    change offset (torusDist (corner g i) x) (torusDist (corner g i) x) ≤ _ ∧
      offset (side (corner g i) x) 0 ≤ _
    unfold offset
    constructor <;> omega

def perList (g : Mesh L n h) (F : Interaction e) (i : Torus n) (j : Fin F.count) :=
  crosses (vertex g i) (F.supp j)

theorem per_positions (hs : Sheet d₀ r J z F)
    (g : Mesh L n h) (f : TwoD.J.Frame e n) (i : Torus n) (u k : ℕ) :
    ∃ l, Tagged (perList g F i) l (baseTag h) ∧
      Positioned (chart g f i) h u k (slack r) F (perList g F i) l := by
  apply choose_locations hs
  intro j hj
  obtain ⟨x,hx,h₁⟩ := hj.1
  have hm := vertex_dist h₁
  have hd := d_le_R (corner g i) x
  have hn := perimeter_near hs hj hx
  refine ⟨x,hx,(.perimeter,side (corner g i) x),hd.trans hm,?_⟩
  change offset (torusDist (corner g i) x) (80*h) ≤ _ ∧
    offset (side (corner g i) x) (side (corner g i) x) ≤ _
  unfold offset
  unfold offset at hn
  constructor <;> omega

theorem shell_outer (hf : f.ringSet = margin g) (hu : u ≤ 66*h) (hk : k ≤ h) (hh : 0 < h)
    (i : Torus n) :
    shellAt g i ⊆ outer (chart g f i) u k := by
  intro x hx
  have ha : x ∈ (chart g f i).active := by
    change x ∈ vertex g i ∪ f.ringSet i
    rw [hf]
    exact shell_inc g i hx
  obtain ⟨_,y,hy,hy'⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp hx).2
  have hm : 80*h ≤ torusDist (corner g i) y :=
    le_of_not_gt fun ht => (Finset.mem_compl.mp hy) (patch_in ht)
  have ht := TwoD.B.torus_triangle (corner g i) x y
  have hd := d_le_R (corner g i) x
  rw [TwoD.B.torus_symm y x] at hy'
  refine Finset.mem_filter.mpr ⟨ha,?_⟩
  change 100*u + 6*(100*k+side (corner g i) x) < 100*torusDist (corner g i) x
  omega

end TwoD.X
