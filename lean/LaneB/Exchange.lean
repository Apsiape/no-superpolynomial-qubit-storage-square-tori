import LaneB.Register
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


abbrev Twin (d : Sites S) := Op (Config d × Config d)

def exchanged (s : Finset S) (p : Config d × Config d) :=
  (patch s p.2 p.1, patch s p.1 p.2)

theorem twice (s : Finset S) (p : Config d × Config d) :
    exchanged s (exchanged s p) = p := by
  apply Prod.ext <;> funext x <;> by_cases hx : x ∈ s <;> simp [exchanged,patch,hx]

theorem exchanged_union {s t : Finset S} (h : Disjoint s t) (p : Config d × Config d) :
    exchanged s (exchanged t p) = exchanged (s ∪ t) p := by
  apply Prod.ext <;> funext x <;> by_cases hx : x ∈ s
  all_goals
    first | simp [exchanged,patch,hx,Finset.disjoint_left.mp h hx]
          | simp [exchanged,patch,hx]

def siteSwap (d : Sites S) (s : Finset S) : Twin d :=
  Matrix.of fun p q => if q = exchanged s p then 1 else 0

theorem exchange_mul (s : Finset S) (X : Twin d) (p q : Config d × Config d) :
    (siteSwap d s * X) p q = X (exchanged s p) q := by
  simp [Matrix.mul_apply,siteSwap,ite_mul]

theorem exchange_adj (d : Sites S) (s : Finset S) : (siteSwap d s)ᴴ = siteSwap d s := by
  ext p q
  simp only [conjTranspose_apply,siteSwap,of_apply,apply_ite,star_one,star_zero]
  have g : (p = exchanged s q) ↔ (q = exchanged s p) := by
    constructor <;> rintro rfl <;> rw [twice]
  split_ifs <;> first | rfl | tauto

theorem mul_exchange (s : Finset S) (X : Twin d) (p q : Config d × Config d) :
    (X * siteSwap d s) p q = X p (exchanged s q) := by
  have h := congrArg star (exchange_mul s Xᴴ q p)
  rw [← conjTranspose_apply,conjTranspose_mul,exchange_adj,conjTranspose_conjTranspose] at h
  simpa using h

theorem exchange_sq (d : Sites S) (s : Finset S) :
    siteSwap d s * siteSwap d s = 1 := by
  ext p q
  rw [exchange_mul]
  simp [siteSwap,twice,Matrix.one_apply,eq_comm]

theorem exchange_unitary (d : Sites S) (s : Finset S) :
    siteSwap d s ∈ unitary (Twin d) := by
  constructor <;> change _ = (1 : Twin d)
  · change (siteSwap d s)ᴴ * siteSwap d s = 1
    rw [exchange_adj,exchange_sq]
  · change siteSwap d s * (siteSwap d s)ᴴ = 1
    rw [exchange_adj,exchange_sq]

theorem exchange_empty (d : Sites S) : siteSwap d ∅ = 1 := by
  ext p q
  have e (i j : Config d) : patch ∅ i j = j := by funext x; simp [patch]
  simp [siteSwap,exchanged,e,Matrix.one_apply,eq_comm]

theorem exchange_union (d : Sites S) {s t : Finset S} (h : Disjoint s t) :
    siteSwap d s * siteSwap d t = siteSwap d (s ∪ t) := by
  ext p q
  rw [exchange_mul]
  simp only [siteSwap,of_apply,exchanged_union h.symm,Finset.union_comm t]

theorem exchange_all (d : Sites S) (A B : Alg d) :
    siteSwap d Finset.univ * (A ⊗ₖ B) * siteSwap d Finset.univ = B ⊗ₖ A := by
  ext p q
  rw [mul_exchange,exchange_mul]
  have e (i j : Config d) : patch Finset.univ i j = i := by funext x; simp [patch]
  simp [kroneckerMap_apply,exchanged,e,mul_comm]

theorem unit_row (x : S) (a b : Local d x) (i j : Config d) :
    unitAt d x a b i j = if i x = a ∧ j = patch {x} (fill d x b) i then 1 else 0 := by
  rw [unit_mask,mask_row]
  simp [matchOn,fill]
  congr 1

theorem exchange_single (d : Sites S) (x : S) :
    siteSwap d {x} = ∑ a, ∑ b, unitAt d x a b ⊗ₖ unitAt d x b a := by
  ext p q
  have h (i j : Config d) : patch {x} (fill d x (j x)) i = patch {x} j i := by
    funext y
    by_cases he : y = x
    · subst y; simp [patch,fill]
    · simp [patch,he]
  simp only [Matrix.sum_apply,kroneckerMap_apply,unit_row]
  rw [Finset.sum_eq_single (p.1 x)]
  · rw [Finset.sum_eq_single (p.2 x)]
    · simp only [h,siteSwap,of_apply,exchanged,Prod.ext_iff,true_and]
      split_ifs <;> simp_all
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · intro a _ ha; simp [Ne.symm ha]
  · simp

theorem exchange_away {A : Alg d} {s t : Finset S} (ha : Supported d t A)
    (h : Disjoint s t) :
    Commute (siteSwap d s) (A ⊗ₖ (1 : Alg d)) ∧ Commute (siteSwap d s) ((1 : Alg d) ⊗ₖ A) := by
  induction s using Finset.induction_on with
  | empty => simp [exchange_empty]
  | @insert x s hx ih =>
    rw [Finset.disjoint_insert_left] at h
    rw [← Finset.singleton_union,← exchange_union d (by simpa : Disjoint {x} s),exchange_single]
    obtain ⟨g,k⟩ := ih h.2
    have e := support_iff_miss.mp ha x h.1
    constructor
    · refine Commute.mul_left ?_ g
      show _ * _ = _ * _
      simp only [Matrix.sum_mul,Matrix.mul_sum,← mul_kronecker_mul,mul_one,one_mul]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [(e a b).eq]
    · refine Commute.mul_left ?_ k
      show _ * _ = _ * _
      simp only [Matrix.sum_mul,Matrix.mul_sum,← mul_kronecker_mul,mul_one,one_mul]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [(e b a).eq]


end TwoD.B
