import LaneX.Address
import LaneX.Omissions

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
set_option maxHeartbeats 1400000

variable {i : Torus n} {f : TwoD.J.Frame e n} {p : Fin F.count → Prop}
variable {u k w : ℕ} {a : Axes (Torus L)} {l : Fin F.count → Address}
variable {Z : ℝ → Alg e} {y : ℝ} {s : Finset (Torus L)} {b : Bool}

def shellTerm (F : Interaction e) (Z : ℝ → Alg e) (y : ℝ) (s : Finset (Torus L))
    (b : Bool) (j : ℕ) (v : Fin F.count) (t : ℝ) :=
  orientTerm b (projectOnto e s (shell (F.supp v) (cutIntegral y (Z t) (F.term v)) j))

def collate (F : Interaction e) (p : Fin F.count → Prop) (l : Fin F.count → Address)
    (Z : ℝ → Alg e) (y : ℝ) (s : Finset (Torus L)) (b : Bool) (w : ℕ) : ChartTable e where
  radii := (Finset.range (L+1)).image fun j => w+j
  sites := (Finset.univ.filter p).image l
  entry := fun m z t => ∑ v ∈ bucket p l z, shellTerm F Z y s b (m-w) v t

def quoted (w d₀ : ℕ) (r J : ℝ) (z : ℕ) (q : ℝ) :=
  loadBound w z * (atomPrice 0 d₀ r J z q + atomPrice (1/2) d₀ r J z q) * exp (q*w)

structure Along (d₀ : ℕ) (r J : ℝ) (z : ℕ) (Z : ℝ → Alg e) : Prop where
  cont : Continuous Z
  herm : ∀ t, (Z t).IsHermitian
  sheet : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ D : Interaction e, Sheet d₀ r J z D ∧ Z t = energy D

theorem shell_cont {X : ℝ → Alg e} (hc : Continuous X) (a : Finset (Torus L)) (j : ℕ) :
    Continuous (fun t => shell a (X t) j) := by
  have ht (n) : Continuous (fun t => truncate a n (X t)) :=
    (projectOnto e (ballOn a n)).continuous.comp hc
  cases j with
  | zero => exact ht 0
  | succ n => exact (ht _).sub (ht _)

theorem head_cont (hc : Along d₀ r J z Z) (hy : |y| ≤ 1/2) (F : Interaction e)
    (s : Finset (Torus L)) (b : Bool) (j : ℕ) (v : Fin F.count) :
    Continuous (shellTerm F Z y s b j v) := by
  have ht := (projectOnto e s).continuous.comp
    (shell_cont (cut_integral_cont hc.cont hc.herm (F.term v) hy) (F.supp v) j)
  cases b
  · exact ht
  · exact ht.neg

theorem head_bound (hs : Sheet d₀ r J z F) (hc : Along d₀ r J z Z)
    (hy : y = 0 ∨ y = 1/2) (hq : 0 ≤ q) (s : Finset (Torus L)) (b : Bool)
    (j : ℕ) (v : Fin F.count) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖shellTerm F Z y s b j v t‖ ≤ (atomPrice 0 d₀ r J z q + atomPrice (1/2) d₀ r J z q) *
      exp (-q*j) := by
  have hm : |y| ≤ 1/2 := by rcases hy with rfl|rfl <;> norm_num
  obtain ⟨D,hD,he⟩ := hc.sheet _ ht
  have h₁ : (F.supp v).card ≤ (2*⌈r⌉₊+1)^2 := ((sheet_bounded one_pos hs).2 v).1
  have h₂ := (hs.2 v).1.trans (le_abs_self J)
  have hh : atomPrice y d₀ r J z q ≤ atomPrice 0 d₀ r J z q + atomPrice (1/2) d₀ r J z q := by
    rcases hy with rfl|rfl
    · exact le_add_of_nonneg_right (price_nonneg _ _ _ _ _ _)
    · exact le_add_of_nonneg_left (price_nonneg _ _ _ _ _ _)
  have hu : ∀ X : Alg e, ‖orientTerm b X‖ = ‖X‖ := by cases b <;> simp [orientTerm]
  rw [shellTerm,hu,he]
  apply (project_norm _ _).trans
  apply (cut_shell hq hm hD (F.localTerm v) h₁ j).trans
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left h₂ (letterCost_nn _ _ _ _ _ _ _)).trans hh) (exp_pos _).le

theorem collate_listed (hs : Sheet d₀ r J z F)
    (hp : Positioned (chart g f i) h u k w F p l)
    (hn : ∀ j, p j → (F.supp j).Nonempty) (hc : Along d₀ r J z Z)
    (hy : y = 0 ∨ y = 1/2) (hsub : s ⊆ (chart g f i).active) (b : Bool) :
    Listed (chart g f i) h u k (quoted w d₀ r J z) (collate F p l Z y s b w) := by
  have hy' : |y| ≤ 1/2 := by rcases hy with rfl|rfl <;> norm_num
  constructor
  · intro q _
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (price_nonneg _ _ _ _ _ _) (price_nonneg _ _ _ _ _ _))) (exp_pos _).le
  · intro m _ a _
    exact continuous_finsetSum (bucket p l a) fun v _ => head_cont hc hy' F s b (m-w) v
  · intro m hm a _ t
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hm
    simp only [collate]
    refine supported_sum (bucket p l a) fun v hv => ?_
    obtain ⟨hx,ha⟩ := (Finset.mem_filter.mp hv).2
    subst a
    have he := located_ball hp hx hsub
      (shell_supported (F.supp v) (cutIntegral y (Z t) (F.term v)) j)
    simp only [shellTerm,Nat.add_sub_cancel_left,orientTerm]
    split
    · simpa using! supported_scale he (-1)
    · exact he
  · intro q hq m hm a _ t ht
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hm
    simp only [collate,Nat.add_sub_cancel_left]
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum (fun v _ => head_bound hs hc hy hq s b j v ht)).trans
    rw [Finset.sum_const,nsmul_eq_mul]
    have h₁ := price_nonneg 0 d₀ r J z q
    have h₂ := price_nonneg (1/2) d₀ r J z q
    apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (bucket_count hs hn hp a))
      (by positivity)).trans_eq
    rw [quoted,Nat.cast_add,mul_assoc _ (exp (q*w)),← Real.exp_add,
      show q*w+ -q*((w:ℝ)+j) = -q*j by ring,mul_assoc]

theorem collect_buckets {M : ℕ} (p : Fin M → Prop) (l : Fin M → Address) (X : Fin M → Alg e) :
    (∑ z ∈ (Finset.univ.filter p).image l, ∑ v ∈ bucket p l z, X v) =
      ∑ v ∈ Finset.univ.filter p, X v := by
  simp only [bucket,← Finset.filter_filter]
  exact Finset.sum_fiberwise_of_maps_to (fun _ hv => Finset.mem_image_of_mem l hv) _

theorem collate_eq {K V : Alg e} (hl : ListCut F K V p) (hz : ∀ t, (Z t).IsHermitian)
    (hy : |y| ≤ 1/2) (l : Fin F.count → Address) (w : ℕ) (s : Finset (Torus L)) (b : Bool) (t : ℝ) :
    driveSum (collate F p l Z y s b w) t =
      orientTerm b (projectOnto e s (cutIntegral y (Z t) V)) := by
  simp only [driveSum,collate]
  rw [Finset.sum_image (show Set.InjOn (fun j : ℕ => w+j) _ from
    (show Function.Injective (fun j : ℕ => w+j) from fun _ _ h => Nat.add_left_cancel h).injOn)]
  simp only [Nat.add_sub_cancel_left,collect_buckets]
  rw [Finset.sum_comm]
  let a := Finset.univ.filter p
  have hv : V = ∑ j : a, F.term j := hl.varies.trans ((part_eq _ _).trans
    (Finset.sum_attach a F.term).symm)
  rw [hv,cut_sum (hz t) _ hy]
  rw [show (∑ j : a, cutIntegral y (Z t) (F.term j)) =
      ∑ j ∈ a, cutIntegral y (Z t) (F.term j) from
        Finset.sum_attach a (fun j => cutIntegral y (Z t) (F.term j))]
  cases b <;> simp only [shellTerm,orientTerm,Bool.false_eq_true,ite_true,ite_false,
    Finset.sum_neg_distrib,← map_sum] <;>
    congr 1
  all_goals
    first | apply Finset.sum_congr rfl | (congr 1; apply Finset.sum_congr rfl)
    intro j hj
    exact shell_exact (hl.nonempty j (Finset.mem_filter.mp hj).2) _

end TwoD.X
