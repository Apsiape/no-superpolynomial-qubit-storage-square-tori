import LaneX.Diagonals
import LaneX.Product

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
variable {a : Axes S} {u k i R D : ℕ} {v : Bool}

/- Group physical roots only after obtaining their individual radius bounds. -/
structure ChartTable (d : Sites S) where
  radii : Finset ℕ
  sites : Finset Address
  entry : ℕ → Address → ℝ → Alg d

def driveSum (W : ChartTable d) (t : ℝ) :=
  ∑ i ∈ W.radii, ∑ z ∈ W.sites, W.entry i z t

def selectTerms (W : ChartTable d) (p : ℕ → Address → Prop) : ChartTable d :=
  ⟨W.radii,W.sites,fun i z => if p i z then W.entry i z else fun _ => 0⟩

structure Listed (a : Axes S) (h u k : ℕ) (E : ℝ → ℝ) (W : ChartTable d) : Prop where
  pos : ∀ q, 0 ≤ q → 0 ≤ E q
  cont : ∀ i ∈ W.radii, ∀ z ∈ W.sites, Continuous (W.entry i z)
  place : ∀ i ∈ W.radii, ∀ z ∈ W.sites, ∀ t,
    Supported d (rootBall a h u k z.2 z.1 i) (W.entry i z t)
  price : ∀ q : ℝ, 0 ≤ q → ∀ i ∈ W.radii, ∀ z ∈ W.sites, ∀ t ∈ Set.Icc (0:ℝ) 1,
    ‖W.entry i z t‖ ≤ E q * exp (-q*i)

variable {W : ChartTable d} {E : ℝ → ℝ}

theorem select_listed (hw : Listed a h u k E W) (p : ℕ → Address → Prop) :
    Listed a h u k E (selectTerms W p) := by
  refine ⟨hw.pos,?_,?_,?_⟩
  · intro i hi z hz
    dsimp only [selectTerms]
    split
    · exact hw.cont i hi z hz
    · exact continuous_const
  · intro i hi z hz t
    dsimp only [selectTerms]
    split
    · exact hw.place i hi z hz t
    · exact TwoD.B.sup_zero _ _
  · intro q hq i hi z hz t ht
    dsimp only [selectTerms]
    split
    · exact hw.price q hq i hi z hz t ht
    · rw [norm_zero]
      exact mul_nonneg (hw.pos q hq) (exp_pos _).le

theorem drive_cont (hw : Listed a h u k E W) : Continuous (driveSum W) :=
  continuous_finsetSum _ fun i hi => continuous_finsetSum _ (hw.cont i hi)

theorem drive_support (hw : Listed a h u k E W) (t : ℝ) :
    Supported d a.active (driveSum W t) :=
  supported_sum _ fun i hi => supported_sum _ fun z hz =>
    supported_mono (Finset.filter_subset _ _) (hw.place i hi z hz t)

theorem select_support (hw : Listed a h u k E W) {p : ℕ → Address → Prop} {s : Finset S}
    (hp : ∀ i ∈ W.radii, ∀ z ∈ W.sites, p i z → rootBall a h u k z.2 z.1 i ⊆ s) (t : ℝ) :
    Supported d s (driveSum (selectTerms W p) t) := by
  refine supported_sum _ fun i hi => supported_sum _ fun z hz => ?_
  dsimp only [selectTerms]
  split
  · next h' => exact supported_mono (hp i hi z hz h') (hw.place i hi z hz t)
  · exact TwoD.B.sup_zero _ _

theorem sum_pairs {α β M : Type} [AddCommMonoid M] (s : Finset α) (t : Finset β)
    (f : α → β → M) :
    (∑ p : s × t, f p.1 p.2) = ∑ i ∈ s, ∑ j ∈ t, f i j := by
  rw [Fintype.sum_prod_type]
  refine Eq.trans ?_ (Finset.sum_attach s (fun i => ∑ j ∈ t, f i j))
  exact Finset.sum_congr rfl fun i _ => Finset.sum_attach t (f i)

theorem geom_on (s : Finset ℕ) : ∑ i ∈ s, exp (-1*(i:ℝ)) ≤ 2 := by
  refine le_trans ?_ (exp_tail_sum (q := 1) le_rfl (s.sup id+1))
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))) (fun _ _ _ => (exp_pos _).le)

theorem table_bin (hw : Listed a h u k E W) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (v : Bool) (R D : ℕ) (hq : 0 ≤ q) :
    BinBound (fun p : W.radii × W.sites => indexOf h u k v R D p.2)
      (fun p => exp (q*↑(2*p.1.val:ℕ))*‖W.entry p.1 p.2 t‖) (56*E (1+2*q)) := by
  intro m
  let b := indexOf h u k v R D
  rw [sum_pairs W.radii W.sites (fun i z =>
    if b z = m then exp (q*↑(2*i:ℕ))*‖W.entry i z t‖ else 0)]
  have hp := hw.pos (1+2*q) (by positivity)
  calc
    _ ≤ ∑ i ∈ W.radii, (28*E (1+2*q))*exp (-1*i) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← Finset.sum_filter]
      apply (Finset.sum_le_sum (g := fun _ => E (1+2*q)*exp (-1*i)) ?_).trans
      · rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast track_count h u k v R D m W.sites)
          (by positivity)
      · intro z hz
        refine (mul_le_mul_of_nonneg_left
          (hw.price (1+2*q) (by positivity) _ hi _ (Finset.mem_filter.mp hz).1 t ht)
          (exp_pos _).le).trans_eq ?_
        rw [mul_left_comm,← Real.exp_add,Nat.cast_mul,Nat.cast_ofNat]
        congr 2
        ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (geom_on _) (by positivity)).trans_eq (by ring)

def lowPrice (E : ℝ → ℝ) := 56*E 1
def highPrice (E : ℝ → ℝ) (q : ℝ) := 56*E (1+2*(2*q+1))

theorem table_projected (hw : Listed a h u k E W) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (v : Bool) (R D : ℕ) (hq : 0 ≤ q) :
    Projected (axes a v R D) (driveSum W t) (lowPrice E) (highPrice E q) q := by
  refine ⟨W.radii × W.sites,inferInstance,fun p => indexOf h u k v R D p.2,fun p => 2*p.1.val,
    fun p => W.entry p.1 p.2 t,(sum_pairs _ _ (fun i z => W.entry i z t)).symm,
    fun p => supported_mono (project_window a h u k _ v R D p.2)
      (hw.place _ p.1.property _ p.2.property t),?_,table_bin hw ht v R D (by positivity)⟩
  simpa only [lowPrice,zero_mul,Real.exp_zero,one_mul,mul_zero,add_zero] using
    table_bin hw ht v R D (le_refl 0)

end TwoD.X
