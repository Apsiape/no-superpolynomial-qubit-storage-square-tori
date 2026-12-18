import LaneB.ExchangeKick
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


theorem both_away {A : Alg d} {s t : Finset S} (ha : Supported d t A) (hd : Disjoint s t) :
    siteSwap d s * both A * siteSwap d s = both A := by
  obtain ⟨h,k⟩ := exchange_away ha hd
  rw [both,(h.add_right k).eq,mul_assoc,exchange_sq,mul_one]

theorem both_inside {A : Alg d} {s t : Finset S} (ha : Supported d t A) (hs : t ⊆ s) :
    siteSwap d s * both A * siteSwap d s = both A := by
  have e : siteSwap d s = siteSwap d Finset.univ * siteSwap d sᶜ := by
    have he : siteSwap d s * siteSwap d sᶜ = siteSwap d Finset.univ := by
      rw [exchange_union d disjoint_compl_right,Finset.union_compl]
    rw [← he,mul_assoc,exchange_sq,mul_one]
  have f : siteSwap d s = siteSwap d sᶜ * siteSwap d Finset.univ := by
    simpa only [conjTranspose_mul,exchange_adj] using congrArg Matrix.conjTranspose e
  have g (U V X : Twin d) : U*V*X*(V*U) = U*(V*X*V)*U := by simp only [mul_assoc]
  rw [congrArg (fun U => U * both A) e,f,g,both_away ha
      (Finset.disjoint_left.mpr fun x hx hxt => Finset.mem_compl.mp hx (hs hxt))]
  rw [both,mul_add,add_mul,exchange_all,exchange_all,add_comm]

theorem both_scoped {A : Alg d} {t : Finset S} (ha : Supported d t A) (s : Finset S) :
    siteSwap d s * both A * siteSwap d s =
      siteSwap d (s ∩ t) * both A * siteSwap d (s ∩ t) := by
  have h : Disjoint (s ∩ t) (s \ t) := Finset.disjoint_left.mpr fun _ hx hy =>
    (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp hx).2
  have e : siteSwap d (s ∩ t) * siteSwap d (s \ t) = siteSwap d s := by
    rw [exchange_union d h];congr 1;ext; simp;tauto
  have f : siteSwap d (s \ t) * siteSwap d (s ∩ t) = siteSwap d s := by
    simpa only [conjTranspose_mul,exchange_adj] using congrArg Matrix.conjTranspose e
  rw [congrArg (fun U => U * both A) e.symm,← f]
  have g (U V X : Twin d) : U*V*X*(V*U) = U*(V*X*V)*U := by simp only [mul_assoc]
  rw [g,both_away ha
    (Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hx).2 hy)]

theorem both_short {b : Bounds} {β : ℝ} {h : Interaction d}
    (hh : Bounded b β h) {t : ℝ} (ht : |t| ≤ s₀ b) (i : Fin h.count) :
    ‖kick (both (β • energy h)) t (both (β • h.term i))‖ ≤ 4*b.J₀ := by
  have hm := (hh.2 i).1
  have hs : Supported d (h.supp i) (β • h.term i) := by
    obtain ⟨A,e⟩ := h.localTerm i
    refine ⟨β • A,?_⟩
    ext; simp [e,embed,smul_ite]
  have hu := (short_supported b h β hh _ hm _ hs t ht).trans
    (mul_le_mul_of_nonneg_left (hh.2 i).2 (by norm_num))
  have e (K X Y : Twin d) : kick K t (X+Y) = kick K t X + kick K t Y := by
    simp only [kick,mul_add,add_mul]
  conv => lhs; arg 1; arg 3; unfold both
  rw [e,both_kick,both_kick,kick_id]
  apply (norm_add_le _ _).trans
  have hl := (kron_bound (kick (β • energy h) t (β • h.term i)) (1:Alg d)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (unitary_bound (one_mem _))).trans hu)
  have hr := (kron_bound (1:Alg d) (kick (β • energy h) t (β • h.term i))).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (unitary_bound (one_mem _))).trans hu)
  exact (add_le_add hl hr).trans_eq (by ring)

def termPrice (b : Bounds) : ℝ :=
  4*b.J₀ + (swapCost b)^b.m₀ * (4*b.J₀) * (swapCost b)^b.m₀

theorem termPrice_nn (b : Bounds) : 0 ≤ termPrice b := by
  have h := zero_le_one.trans b.hJ
  have h' := zero_le_one.trans (swapCost_ge b)
  unfold termPrice; positivity

theorem difference_kick {b : Bounds} {β : ℝ} {h : Interaction d}
    (hh : Bounded b β h) {t : ℝ} (ht : |t| ≤ s₀ b) (s : Finset S) (i : Fin h.count) :
    let A := both (β • h.term i)
    ‖kick (both (β • energy h)) t (A - siteSwap d s * A * siteSwap d s)‖ ≤ termPrice b := by
  dsimp only
  have hs : Supported d (h.supp i) (β • h.term i) := by
    obtain ⟨A,e⟩ := h.localTerm i
    refine ⟨β • A,?_⟩
    ext; simp [e,embed,smul_ite]
  have hp := (kick_exchange hh ht (s ∩ h.supp i)).trans
    (pow_le_pow_right₀ (swapCost_ge b) ((Finset.card_le_card Finset.inter_subset_right).trans (hh.2 i).1))
  have hk := both_short hh ht i
  have e (K X Y : Twin d) : kick K t (X-Y) = kick K t X - kick K t Y := by
    simp only [kick,mul_sub,sub_mul]
  rw [both_scoped hs,e,kick_product,kick_product]
  apply (norm_sub_le _ _).trans
  have hb := (norm_mul_le _ _).trans (mul_le_mul hp hk (norm_nonneg _) ((norm_nonneg _).trans hp))
  exact add_le_add hk ((norm_mul_le _ _).trans
    (mul_le_mul hb hp (norm_nonneg _) ((norm_nonneg _).trans hb)))


end TwoD.B
