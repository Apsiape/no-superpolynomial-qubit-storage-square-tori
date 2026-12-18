import LaneX.Hats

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
variable {D : ℕ → Finset S} {X : Alg d} {M : ℝ}

theorem finite_collection (he : Expanded d D q X M) :
    ∃ (N : ℕ) (Y : ℕ → Alg d), (∀ m ≥ N, ∑ j ∈ Finset.range m, Y j = X) ∧
      ∀ j, Supported d (D j) (Y j) ∧ exp (q*j)*‖Y j‖ ≤ M := by
  induction he with
  | @single X i hs =>
    refine ⟨i+1,fun j => if i = j then X else 0,?_,?_⟩
    · intro m hm
      simp [Finset.mem_range,show i < m by omega]
    · intro j
      by_cases h : i = j
      · subst j
        simp [hs]
      · simp only [ite_eq_right h]
        exact ⟨TwoD.B.sup_zero _ _,by simp; positivity⟩
  | @add X Y M N _ _ ih il =>
    obtain ⟨m,U,hu,hu'⟩ := ih
    obtain ⟨n,V,hv,hv'⟩ := il
    refine ⟨max m n,fun j => U j+V j,?_,?_⟩
    · intro k hk
      rw [Finset.sum_add_distrib,hu _ (by omega),hv _ (by omega)]
    · intro j
      refine ⟨TwoD.B.support_iff_miss.mpr fun x hx a b =>
        (TwoD.B.support_iff_miss.mp (hu' j).1 x hx a b).add_left
          (TwoD.B.support_iff_miss.mp (hv' j).1 x hx a b),?_⟩
      exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (exp_pos _).le).trans
        (by rw [mul_add]; exact add_le_add (hu' j).2 (hv' j).2)
  | relax _ h ih =>
    obtain ⟨n,Y,he,hb⟩ := ih
    exact ⟨n,Y,he,fun j => ⟨(hb j).1,(hb j).2.trans h⟩⟩

variable {a : Axes S} {h u k : ℕ} {E : ℝ → ℝ} {W : ChartTable d} {V : Alg d}

def initialCost (E : ℝ → ℝ) (q : ℝ) :=
  exp (growthCost E q)*E (growthCost E q+1)

def directCost (E : ℝ → ℝ) (A : ℝ) := 4*initialCost E (ask A+28)

theorem group_spread (hw : Listed a h u k E W) (hg : Growth a (growthCost E) V)
    (hq : 1 ≤ q) (p : ℕ → Address → Prop) (z : Address) (hz : z ∈ W.sites)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Expanded d (rootBall a h u k z.2 z.1) q
      (similarity V (∑ s ∈ W.radii, (selectTerms W p).entry s z t)) (2*initialCost E q) := by
  let W' := selectTerms W p
  let R := growthCost E q
  have hr : 1 ≤ R := hg.rate q hq
  have hp : 0 ≤ E (R+1) := hw.pos _ (by linarith)
  have hc : 0 ≤ initialCost E q := mul_nonneg (exp_pos _).le hp
  have h' := select_listed hw p
  have he (s : ℕ) (hs : s ∈ W.radii) : Expanded d (rootBall a h u k z.2 z.1) q
      (similarity V (W'.entry s z t)) (exp (-1*s)*initialCost E q) := by
    apply (hg.acts q hq _ _ s _ (h'.place s hs z hz t)).relax
    apply (mul_le_mul_of_nonneg_left (h'.price (R+1) (by linarith) s hs z hz t ht) (exp_pos _).le).trans_eq
    change exp (R*((s:ℝ)+1))*(E (R+1)*exp (-(R+1)*s)) = exp (-1*s)*(exp R*E (R+1))
    rw [mul_left_comm,← Real.exp_add,← mul_assoc,← Real.exp_add,mul_comm (E _)]
    congr 2
    ring
  rw [map_sum]
  apply (TwoD.J.expanded_sum he).relax
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (geom_on _) hc

theorem direct_letters (hw : Listed a h u k E W) (hg : Growth a (growthCost E) V)
    (ha : 0 ≤ A) (hb : directCost E A ≤ B)
    (p : ℕ → Address → Prop) (Z : Finset Address) (hz : Z ⊆ W.sites)
    (he : ∀ s z, p s z → z ∈ W.sites → z ∈ Z) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ (M : Finset ℕ) (Y : ℕ → Address → Alg d),
      similarity V (driveSum (selectTerms W p) t) = ∑ s ∈ M, ∑ z ∈ Z, Y s z ∧
      ∀ s ∈ M, ∀ z ∈ Z, Supported d (rootBall a h u k z.2 z.1 s) (Y s z) ∧
        2*‖Y s z‖ ≤ B*exp (-(ask A+28)*s) := by
  let q := ask A+28
  have hq : 1 ≤ q := by unfold q ask; linarith
  have hf (z : Address) (hz' : z ∈ Z) :=
    finite_collection (group_spread hw hg hq p z (hz hz') ht)
  choose! n Y hy hm using hf
  let m := Z.sup n
  refine ⟨Finset.range m,fun s z => Y z s,?_,?_⟩
  · unfold driveSum
    rw [Finset.sum_comm,Finset.sum_comm (s := Finset.range m),map_sum]
    symm
    apply (Finset.sum_congr rfl (fun z hz' => hy z hz' m (Finset.le_sup hz'))).trans
    apply Finset.sum_subset hz
    intro z hz' hn
    rw [Finset.sum_eq_zero, map_zero]
    intro s _
    simp [selectTerms,show ¬p s z from fun h => hn (he s z h hz')]
  · intro s _ z hz'
    refine ⟨(hm z hz' s).1,?_⟩
    rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
    change 2*‖Y z s‖*exp (q*s) ≤ B
    rw [mul_assoc,mul_comm ‖_‖]
    exact (mul_le_mul_of_nonneg_left (hm z hz' s).2 (by norm_num : (0:ℝ) ≤ 2)).trans
      (by unfold directCost at hb; unfold q; linarith)

end TwoD.X
