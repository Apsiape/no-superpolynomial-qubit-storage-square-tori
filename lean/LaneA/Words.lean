import LaneA.Letter
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.A
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 180000


def Raw (F : Tests d) (k : ℕ) (U : Alg d) : Prop :=
  ∃ f : Fin k → Alg d, U = (List.ofFn f).prod ∧ ∀ i, ∃ x a, f i = letter F x a

theorem raw_cons {F : Tests d} {k : ℕ} {U : Alg d} (hu : Raw F k U) (x : S) (a : Labels d x) :
    Raw F (k+1) (letter F x a * U) := by
  obtain ⟨f,rfl,hf⟩ := hu
  refine ⟨Fin.cons (letter F x a) f,by simp [List.ofFn_succ],fun i => ?_⟩
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ⟨x,a,by simp⟩
  · simpa using hf j

def Expansion (F : Tests d) (k : ℕ) (C : ℝ) (A : Alg d) : Prop :=
  ∃ (n : ℕ) (c : Fin n → ℂ) (U : Fin n → Alg d),
    A = ∑ i, c i • U i ∧ (∑ i, ‖c i‖) ≤ C ∧ ∀ i, Raw F k (U i)

theorem expansion_mk {F : Tests d} {k : ℕ} {C : ℝ} {A : Alg d}
    {I : Type} [Fintype I] (c : I → ℂ) (U : I → Alg d) (h : A = ∑ i, c i • U i)
    (hc : ∑ i, ‖c i‖ ≤ C) (hu : ∀ i, Raw F k (U i)) : Expansion F k C A := by
  let e := (Fintype.equivFin I).symm
  exact ⟨_,c ∘ e,U ∘ e,h.trans (e.sum_comp (fun i => c i • U i)).symm,
    (e.sum_comp (fun i => ‖c i‖)).trans_le hc,fun i => hu _⟩

theorem expand_mask {b : Bounds} {β : ℝ} {h : Interaction d} (hh : Bounded b β h)
    (F : Tests d) (a c : Config d) (s : Finset S) :
    Expansion F s.card (width b ^ s.card) (mask s a c) := by
  induction s using Finset.induction_on with
  | empty =>
    apply expansion_mk (fun _ : Unit => 1) (fun _ => 1)
    · simp [mask_empty]
    · simp
    · intro i
      rw [Finset.card_empty]
      exact ⟨Fin.elim0,by simp,fun j => Fin.elim0 j⟩
  | @insert x s hxs ih =>
    obtain ⟨n,B,U,he,hb,hu⟩ := ih
    have hm : mask (insert x s) a c = mask {x} a c * mask s a c := by
      rw [mask_union (Finset.disjoint_singleton_left.mpr hxs),Finset.singleton_union]
    rw [hm,he,mask_single,site_expand F,Finset.card_insert_of_notMem hxs]
    let v (i : Labels d x) := F.F x i (c x) (a x)
    apply expansion_mk (fun i : Labels d x × Fin n => v i.1 * B i.2)
      (fun i => letter F x i.1 * U i.2)
    · rw [Fintype.sum_prod_type,Matrix.sum_mul]
      simp only [Matrix.mul_sum,smul_mul_assoc,mul_smul_comm,Finset.smul_sum,smul_smul,v]
    · simp only [Fintype.sum_prod_type,norm_mul,← Finset.mul_sum,← Finset.sum_mul]
      rw [pow_succ' (width b) s.card]
      apply mul_le_mul _ hb (Finset.sum_nonneg fun _ _ => norm_nonneg _) (width_pos b).le
      exact (Finset.sum_le_card_nsmul _ _ 1 (fun i _ => test_entry F x i _ _)).trans
        (by simpa using label_count hh x)
    · exact fun i => raw_cons (hu _) _ _

theorem expand_sum {F : Tests d} {k : ℕ} {C M : ℝ} {I : Type} [Fintype I]
    (c : I → ℂ) (A : I → Alg d) (hc : ∀ i, ‖c i‖ ≤ M)
    (h : ∀ i, Expansion F k C (A i)) :
    Expansion F k (Fintype.card I * (M*C)) (∑ i, c i • A i) := by
  unfold Expansion at h
  choose n b U he hb hu using h
  apply expansion_mk (fun j : Σ i, Fin (n i) => c j.1 * b j.1 j.2)
    (fun j => U j.1 j.2)
  · simp only [he,Fintype.sum_sigma,Finset.smul_sum,smul_smul]
  · simp only [Fintype.sum_sigma,norm_mul,← Finset.mul_sum]
    refine (Finset.sum_le_card_nsmul _ _ (M*C) (fun i _ => ?_)).trans (by simp)
    exact mul_le_mul (hc i) (hb i) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      ((norm_nonneg _).trans (hc i))
  exact fun j => hu _ _


def wordCost (b : Bounds) : ℝ :=
  (((b.d₀+1)^b.m₀ : ℕ) : ℝ)^2 * (b.J₀ * width b ^ b.m₀)

theorem wordCost_nn (b : Bounds) : 0 ≤ wordCost b := by
  have hj : 0 < b.J₀ := one_pos.trans_le b.hJ
  have := width_pos b
  unfold wordCost
  positivity

theorem expand_term {b : Bounds} {β : ℝ} {h : Interaction d} (hh : Bounded b β h)
    (F : Tests d) (i : Fin h.count) :
    Expansion F (h.supp i).card (wordCost b) (β • h.term i) := by
  let s := h.supp i
  obtain ⟨A,ha⟩ := h.localTerm i
  let c (p : Piece d s × Piece d s) := β • A p.1 p.2
  have hc (p : Piece d s × Piece d s) : ‖c p‖ ≤ b.J₀ := by
    have he := (entry_le (β • h.term i) (extendCfg s p.1) (extendCfg s p.2)).trans (hh.2 i).2
    rw [ha,Matrix.smul_apply,embed_entry] at he
    exact he
  have hex := expand_sum c _ hc (fun p => expand_mask hh F (extendCfg s p.1) (extendCfg s p.2) s)
  obtain ⟨n,B,U,he,hb,hu⟩ := hex
  refine ⟨n,B,U,?_,hb.trans ?_,hu⟩
  · rw [← he,ha,embed_expand,Fintype.sum_prod_type]
    simp only [Finset.smul_sum,smul_assoc,c]
    rfl
  · have hw : 1 ≤ width b := le_add_of_nonneg_left (sq_nonneg _)
    have hj : 0 < b.J₀ := one_pos.trans_le b.hJ
    have hs : s.card ≤ b.m₀ := (hh.2 i).1
    have hcard := piece_card hh s hs
    rw [Fintype.card_prod,← pow_two,Nat.cast_pow,wordCost]
    gcongr

theorem words (b : Bounds) : ∃ C : ℝ, ∀ (S : Type) [Fintype S] [DecidableEq S]
    (e : Sites S) (h : Interaction e) β, Bounded b β h → ∀ (F : Tests e) i,
    ∃ (n : ℕ) (c : Fin n → ℂ) (U : Fin n → Alg e), β • h.term i = ∑ j, c j • U j ∧
    (∑ j, ‖c j‖) ≤ C ∧ ∀ j, ∃ k ≤ b.m₀, Raw F k (U j) := by
  refine ⟨wordCost b,?_⟩
  intro S _ _ d h β hh F i
  obtain ⟨n,c,U,he,hc,hu⟩ := expand_term hh F i
  exact ⟨n,c,U,he,hc,fun j => ⟨_,(hh.2 i).1,hu j⟩⟩

end TwoD.A
