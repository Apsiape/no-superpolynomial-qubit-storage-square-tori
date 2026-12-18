import LaneX.Spins
import LaneX.Tables
import LaneJ.Chart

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

open Real
set_option maxHeartbeats 1100000

variable {i : Torus n} {f : TwoD.J.Frame e n} {p : Fin F.count → Prop}
variable {u k w j : ℕ} {a : Axes (Torus L)}

def locatedAt (a : Axes S) (h u k w : ℕ) (z : Address) (x : S) :=
  offset (a.R x) (radial h u k z.2 z.1) ≤ w ∧
    offset (a.d x) (transverse k z.2 z.1) ≤ w

def Positioned (a : Axes (Torus L)) (h u k w : ℕ) (F : Interaction e)
    (p : Fin F.count → Prop) (l : Fin F.count → Address) :=
  ∀ j, p j → ∀ x ∈ F.supp j, locatedAt a h u k w (l j) x

def spanSet (j w : ℕ) := Finset.Icc (j-w) (j+w)

theorem span_card (j w : ℕ) : (spanSet j w).card ≤ 2*w+1 := by
  rw [spanSet,Nat.card_Icc]
  omega

theorem span_mem (i j w : ℕ) : i ∈ spanSet j w ↔ offset i j ≤ w := by
  rw [spanSet,Finset.mem_Icc]
  unfold offset
  omega

theorem positions_area (g : Mesh L n h) (f : TwoD.J.Frame e n) (i : Torus n) (u k w : ℕ)
    (z : Address) :
    (Finset.univ.filter (locatedAt (chart g f i) h u k w z)).card ≤ 8*(2*w+1)*(2*w+1) := by
  let R := radial h u k z.2 z.1
  let D := transverse k z.2 z.1
  apply (polar_count (o := corner g i) (R := spanSet R w) (T := spanSet D w) ?_).trans
  · exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (span_card _ _)) (span_card _ _)
  · intro x hx
    rw [span_mem,span_mem]
    exact (Finset.mem_filter.mp hx).2

def bucket {M : ℕ} (p : Fin M → Prop) (l : Fin M → Address) (z : Address) :=
  Finset.univ.filter fun j => p j ∧ l j = z

def loadBound (w z : ℕ) := 8*(2*w+1)*(2*w+1)*z

theorem bucket_count (hs : Sheet d₀ r J z F) (hn : ∀ j, p j → (F.supp j).Nonempty)
    {l : Fin F.count → Address} (hl : Positioned (chart g f i) h u k w F p l)
    (a : Address) : (bucket p l a).card ≤ loadBound w z := by
  apply (touches_bound hs (s := Finset.univ.filter (locatedAt (chart g f i) h u k w a)) ?_).trans
  · exact Nat.mul_le_mul_right _ (positions_area _ _ _ _ _ _ _)
  · intro j hj
    obtain ⟨hp,he⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨x,hx⟩ := hn j hp
    subst a
    exact ⟨x,hx,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl j hp x hx⟩⟩

theorem locate_grow {x y : Torus L} {a : Address}
    (hx : locatedAt (chart g f i) h u k w a x) (hy : torusDist x y ≤ j) :
    locatedAt (chart g f i) h u k (w+j) a y := by
  obtain ⟨h₁,h₂⟩ := axes_lipschitz g f i x y
  obtain ⟨h₃,h₄⟩ := hx
  unfold locatedAt
  unfold offset at h₁ h₂ h₃ h₄ ⊢
  constructor <;> omega

theorem located_ball {l : Fin F.count → Address} (hl : Positioned (chart g f i) h u k w F p l)
    {v : Fin F.count} (hv : p v) {s : Finset (Torus L)} (hs : s ⊆ (chart g f i).active)
    {X : Alg e} (hx : Supported e (ballOn (F.supp v) j) X) :
    Supported e (rootBall (chart g f i) h u k (l v).2 (l v).1 (w+j)) (projectOnto e s X) := by
  have ht := project_support (s ∩ ballOn (F.supp v) j) X
  rw [project_inter,project_fixed hx] at ht
  refine supported_mono ?_ ht
  intro y hy
  obtain ⟨hy,hy'⟩ := Finset.mem_inter.mp hy
  obtain ⟨_,x,hx,hxy⟩ := Finset.mem_filter.mp hy'
  exact Finset.mem_filter.mpr ⟨hs hy,locate_grow (hl v hv x hx) hxy⟩

end TwoD.X
