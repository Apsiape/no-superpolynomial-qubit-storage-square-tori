import LaneJ.TrialCuts
import LaneB.Comparison
import LaneJ.Expanded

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
set_option maxHeartbeats 1300000
variable {a : Axes S} {u k i j R D m₁ : ℕ} {v : Bool}

def proj (v : Bool) (R D x y : ℕ) :=
  if v then offset (x+y) (R+D) else offset (x+D) (R+y)

def upper (v : Bool) (R D x y : ℕ) :=
  if v then decide (R+D ≤ x+y) else decide (R+y ≤ x+D)

def axes (a : Axes S) (v : Bool) (R D : ℕ) (x : S) :=
  proj v R D (a.R x) (a.d x)

def indexOf (h u k : ℕ) (v : Bool) (R D : ℕ) (z : Address) :=
  proj v R D (radial h u k z.2 z.1) (transverse k z.2 z.1)

def kind (h u k : ℕ) (v : Bool) (R D : ℕ) (z : Address) :=
  (z.1,upper v R D (radial h u k z.2 z.1) (transverse k z.2 z.1))

theorem equal_line {a b c d : ℕ} (he : proj v R D a b = proj v R D c d)
    (hh : upper v R D a b = upper v R D c d) :
    a+b = c+d ∨ a+d = c+b := by
  cases v <;> simp only [proj,upper,ite_true,ite_false,Bool.false_eq_true,
    decide_eq_decide,offset] at * <;> omega

theorem track_limit (l : Finset Address) (t : Track × Bool)
    (he : ∀ z ∈ l, kind h u k v R D z = t)
    (hp : ∀ z ∈ l, indexOf h u k v R D z = m₁) : l.card ≤ 2 := by
  have ht (z) (hz : z ∈ l) : z.1 = t.1 := congrArg Prod.fst (he z hz)
  have hi : Set.InjOn Prod.snd (↑l : Set Address) :=
    fun x hx y hy he' => Prod.ext ((ht x hx).trans (ht y hy).symm) he'
  rw [← Finset.card_image_iff.mpr hi]
  apply diagonal_count h u k t.1
  intro i hi j hj
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hj
  have h₁ := (hp x hx).trans (hp y hy).symm
  have h₂ := congrArg Prod.snd ((he x hx).trans (he y hy).symm)
  simp only [kind,indexOf,ht x hx,ht y hy] at h₁ h₂
  exact equal_line h₁ h₂

theorem track_count (h u k : ℕ) (v : Bool) (R D m₁ : ℕ) (l : Finset Address) :
    (l.filter fun z => indexOf h u k v R D z = m₁).card ≤ 28 := by
  let p := l.filter fun z => indexOf h u k v R D z = m₁
  let t : Finset (Track × Bool) := tracks ×ˢ Finset.univ
  let w := fun e => p.filter fun z => kind h u k v R D z = e
  have hi : p ⊆ t.biUnion w := by
    intro z hz
    refine Finset.mem_biUnion.mpr ⟨kind h u k v R D z,?_,Finset.mem_filter.mpr ⟨hz,rfl⟩⟩
    have h₁ : z.1 ∈ tracks := by cases z.1 <;> simp [tracks]
    exact Finset.mem_product.mpr ⟨h₁,Finset.mem_univ _⟩
  have hw (e) : (w e).card ≤ 2 := track_limit _ e
    (fun z hz => (Finset.mem_filter.mp hz).2)
    (fun z hz => (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2)
  apply (Finset.card_le_card hi).trans
  exact (Finset.card_biUnion_le_card_mul t w 2 (fun e _ => hw e)).trans_eq (by decide)

theorem proj_lip {x y c d s : ℕ} (h₁ : offset x c ≤ s) (h₂ : offset y d ≤ s) :
    proj v R D x y ≤ proj v R D c d + 2*s ∧ proj v R D c d ≤ proj v R D x y + 2*s := by
  unfold proj offset at *
  split <;> omega

theorem project_window (a : Axes S) (h u k s : ℕ) (v : Bool) (R D : ℕ) (z : Address) :
    rootBall a h u k z.2 z.1 s ⊆ window (axes a v R D) (indexOf h u k v R D z) (2*s) := by
  intro x hx
  obtain ⟨_,hx,hy⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(proj_lip hx hy).symm⟩

def pairAxes (a : Axes S) (R D : ℕ) :=
  TwoD.B.paired (axes a true R D) (axes a false R D)

theorem axis_zone (a : Axes S) (R D s : ℕ) :
    envelope a R D s ⊆ zone (pairAxes a R D) (2*s) := by
  intro x hx
  obtain ⟨_,hx,hy⟩ := Finset.mem_filter.mp hx
  simp only [mem_zone,pairAxes,TwoD.B.paired,axes,proj,Bool.false_eq_true,ite_true,ite_false,
    max_le_iff,offset] at *
  omega

theorem zone_axis (a : Axes S) (R D s : ℕ) :
    a.active ∩ zone (pairAxes a R D) s ⊆ envelope a R D s := by
  intro x hx
  obtain ⟨ha,hx⟩ := Finset.mem_inter.mp hx
  simp only [mem_zone,pairAxes,TwoD.B.paired,axes,proj,Bool.false_eq_true,ite_true,ite_false,
    max_le_iff,offset] at hx
  exact Finset.mem_filter.mpr ⟨ha,by unfold offset; omega,by unfold offset; omega⟩

theorem axis_expanded {X : Alg d} {K : ℝ}
    (hx : Supported d a.active X) (hu : Expansion (pairAxes a R D) i q K X) :
    Expanded d (envelope a R D) q X (exp (q*i)*K) := by
  obtain ⟨N,Y,he,hy,hb⟩ := hu
  have hz (n) : Supported d (envelope a R D (i+n)) (projectOnto d a.active (Y n)) := by
    apply supported_mono (zone_axis a R D (i+n))
    simpa only [project_inter,project_fixed (hy n)] using
      project_support (a.active ∩ zone (pairAxes a R D) (i+n)) (Y n)
  have ht := TwoD.B.expanded_sum (q := q) i _ hz (Finset.range (N+1))
  rw [← map_sum,he,project_fixed hx] at ht
  refine ht.relax (le_trans ?_ (mul_le_mul_of_nonneg_left hb (exp_pos _).le))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [Nat.cast_add,mul_add,Real.exp_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (project_norm _ _) (exp_pos _).le) (exp_pos _).le

end TwoD.X
