import LaneX.Drivers
import LaneX.Exact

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
set_option maxHeartbeats 1200000

/- A term list, with its unchanged, deleted and restored terms. -/
structure ListCut (F : Interaction e) (K V : Alg e) (p : Fin F.count → Prop) : Prop where
  varies : V = part F p
  nonempty : ∀ i, p i → (F.supp i).Nonempty
  starts : ∃ u : Fin F.count → Prop, K = part F u ∧ ∀ i, u i → ¬p i

variable {K V : Alg e} {p : Fin F.count → Prop}

theorem list_sheet (hs : Sheet d₀ r J z F) (hl : ListCut F K V p)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ D : Interaction e, Sheet d₀ r J z D ∧ K+t • V = energy D := by
  obtain ⟨u,hk,hu⟩ := hl.starts
  let a := fun i => if u i then (1:ℝ) else if p i then t else 0
  refine ⟨weightedTerms F a,⟨hs.1,fun i => ⟨?_,(hs.2 i).2⟩⟩,?_⟩
  · change ‖a i • F.term i‖ ≤ J
    rw [norm_smul,Real.norm_eq_abs]
    apply le_trans _ (hs.2 i).1
    apply mul_le_of_le_one_left (norm_nonneg _)
    unfold a
    split_ifs <;> simp [abs_of_nonneg ht.1,ht.2]
  · rw [hk,hl.varies]
    simp only [part,energy,weightedTerms,Finset.smul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : u i
    · simp [a,h,hu i h]
    · by_cases h' : p i <;> simp [a,h,h']

theorem list_herm (hl : ListCut F K V p) : K.IsHermitian ∧ V.IsHermitian := by
  obtain ⟨u,hk,_⟩ := hl.starts
  rw [hk,hl.varies]
  exact ⟨part_herm _ _,part_herm _ _⟩

theorem list_perimeter (ha : apart F (vertex g)) :
    ListCut F (ground g F) (removed g F) (fun i => ¬kept F (vertex g) i) := by
  refine ⟨wall_sum ha,?_,kept F (vertex g),?_,fun i hi => not_not.mpr hi⟩
  · intro i hi
    obtain ⟨j,⟨x,hx,_⟩,_⟩ := not_not.mp hi
    exact ⟨x,hx⟩
  · simp only [ground,stage,weightedTerms,energy,part]
    exact Finset.sum_congr rfl fun i _ => by split <;> simp

def atom (F : Interaction e) (p : Fin F.count → Prop) (y : ℝ) (Z : Alg e) (i : Indices F) :=
  if p i.2 then shell (F.supp i.2) (cutIntegral y Z (F.term i.2)) i.1.val else 0

theorem atom_total (hl : ListCut F K V p) {Z : Alg e} (hz : Z.IsHermitian) {y : ℝ}
    (hy : |y| ≤ 1/2) :
    cutIntegral y Z V = ∑ i, atom F p y Z i := by
  let a := Finset.univ.filter p
  have hv : V = ∑ i : a, F.term i := hl.varies.trans ((part_eq _ _).trans
    (Finset.sum_attach a F.term).symm)
  rw [hv,cut_sum hz _ hy,Fintype.sum_prod_type,Finset.sum_comm]
  rw [show (∑ i : a, cutIntegral y Z (F.term i)) =
      ∑ i ∈ a, cutIntegral y Z (F.term i) from Finset.sum_attach a (fun i => cutIntegral y Z (F.term i))]
  dsimp only [a]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : p i
  · simp only [atom,h,ite_true]
    have he := shell_exact (hl.nonempty i h) (cutIntegral y Z (F.term i))
    rw [Finset.sum_range] at he
    exact he.symm
  · simp [atom,h]

theorem atom_sup (F : Interaction e) (p : Fin F.count → Prop) (y : ℝ) (Z : Alg e) (i : Indices F) :
    Supported e (rangeAt F i) (atom F p y Z i) := by
  unfold atom
  split
  · exact shell_supported _ _ _
  · simpa using project_support (d := e) (rangeAt F i) 0

def atomPrice (y : ℝ) (d₀ : ℕ) (r J : ℝ) (z : ℕ) (q : ℝ) :=
  letterCost y d₀ r J z q ((2*⌈r⌉₊+1)^2) * |J|

theorem price_nonneg (y : ℝ) (d₀ : ℕ) (r J : ℝ) (z : ℕ) (q : ℝ) :
    0 ≤ atomPrice y d₀ r J z q :=
  mul_nonneg (letterCost_nn _ _ _ _ _ _ _) (abs_nonneg _)

theorem atom_price (hs : Sheet d₀ r J z F) {D : Interaction e} (hd : Sheet d₀ r J z D)
    (p : Fin F.count → Prop) {y : ℝ} (hy : |y| ≤ 1/2) (hq : 0 ≤ q) (i : Indices F) :
    ‖atom F p y (energy D) i‖ ≤ atomPrice y d₀ r J z q * exp (-q * i.1.val) := by
  unfold atom
  split
  · have hn : ‖F.term i.2‖ ≤ |J| := (hs.2 _).1.trans (le_abs_self _)
    have hm : (F.supp i.2).card ≤ (2*⌈r⌉₊+1)^2 := ((sheet_bounded one_pos hs).2 i.2).1
    apply (cut_shell hq hy hd (F.localTerm i.2) hm i.1.val).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (letterCost_nn _ _ _ _ _ _ _))
      (exp_pos _).le
  · rw [norm_zero]
    exact mul_nonneg (price_nonneg _ _ _ _ _ _) (exp_pos _).le

theorem atom_skew (F : Interaction e) (p : Fin F.count → Prop) {Z : Alg e}
    (hz : Z.IsHermitian) (i : Indices F) :
    (atom F p 0 Z i)ᴴ = -atom F p 0 Z i := by
  unfold atom
  split
  · apply shell_anti
    rw [← generator_A hz]
    exact cut_skew hz (F.herm _)
  · simp

def rotationPrice (d₀ : ℕ) (r J : ℝ) (z : ℕ) (q : ℝ) := atomPrice 0 d₀ r J z (2*q+5)

theorem gen_rapid (hs : Sheet d₀ r J z F) (hl : ListCut F K V p) (hq : 0 ≤ q) :
    rapid F q (rotationPrice d₀ r J z q) (genA K V) := by
  intro u hu
  obtain ⟨D,hD,he⟩ := list_sheet hs hl hu
  refine ⟨atom F p 0 (energy D),⟨atom_skew F p (energy_hermitian D),atom_sup _ _ _ _,
    atom_price hs hD p (by norm_num) (by positivity)⟩,?_⟩
  rw [genA,he,generator_A (energy_hermitian D)]
  exact atom_total hl (energy_hermitian D) (by norm_num)

end TwoD.X
