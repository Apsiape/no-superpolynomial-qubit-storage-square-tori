import LaneB.CoastPlan
import LaneB.RadialEcho
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
set_option linter.unusedSectionVars false
open TwoD.J
variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

variable {L h k n m d₀ z : ℕ} {e : Sites (Torus L)} {s : Finset (Torus L)}
  {r J β : ℝ} {F : Interaction e}
def coastMass (m z : ℕ) (r J : ℝ) := (coastCount m ⌈r⌉₊ z : ℝ)*|J|

theorem coastMass_nn (m z : ℕ) (r J : ℝ) : 0 ≤ coastMass m z r J := by
  unfold coastMass; positivity

def excision (F : Interaction d) (u : Finset S) := energy F - energy (parted F u)

theorem excision_herm (F : Interaction d) (u : Finset S) : (excision F u).IsHermitian :=
  (energy_hermitian F).sub (energy_hermitian _)

theorem excision_eq (F : Interaction d) (u : Finset S) :
    excision F u = ∑ i ∈ cutIndices F u, F.term i := by
  rw [excision,energy,energy,parted,prune,cutIndices,Finset.sum_filter]
  dsimp only
  erw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : breaksSet u (F.supp i) <;> simp [retainSide,factorAt,h]

theorem cut_coast (hf : Sheet d₀ r J z F) (hs : s.Nonempty) (hk : ⌈r⌉₊ ≤ k)
    (p : CoastLine s m ⌈r⌉₊ k) :
    Supported e p.band (excision F p.inside) ∧
    ‖excision F p.inside‖ ≤ coastMass m z r J*k := by
  have hu : (cutIndices F p.inside).card ≤ coastCount m ⌈r⌉₊ z*k :=
    (coast_indices hf hs le_rfl p.count).trans_eq (by unfold coastCount; ring)
  rw [excision_eq]
  constructor
  · exact supported_sum _ fun i hi =>
      supported_mono (coast_rim hf hs hk i hi) (F.localTerm i)
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun i _ => (hf.2 i).1.trans (le_abs_self J))).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (abs_nonneg J)).trans_eq
  rw [Nat.cast_mul,coastMass]
  ring

theorem beta_sheet (hf : Sheet d₀ r J z F) (β : ℝ) :
    Sheet d₀ r (|β| * J) z (scaled F β) := by
  refine ⟨hf.1,fun i => ⟨?_,(hf.2 i).2⟩⟩
  change ‖β • F.term i‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf.2 i).1 (abs_nonneg β)

def restoreSide (F : Interaction d) (u v : Finset S) (t : ℝ) : Interaction d where
  count := F.count
  supp := F.supp
  term := fun i => (1-t) • (parted (parted F u) v).term i + t • F.term i
  herm := fun i =>
    (((parted (parted F u) v).herm i).smul (show IsSelfAdjoint (1-t) by simp [IsSelfAdjoint])).add
      ((F.herm i).smul (show IsSelfAdjoint t by simp [IsSelfAdjoint]))
  localTerm := fun i => support_iff_miss.mpr fun x hx a b =>
    ((support_iff_miss.mp (show Supported d (F.supp i) _ from (parted (parted F u) v).localTerm i)
      x hx a b).smul_left (1-t)).add_left
      ((support_iff_miss.mp (F.localTerm i) x hx a b).smul_left t)

theorem restore_sheet (hf : Sheet d₀ r J z F) (u v : Finset (Torus L))
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : Sheet d₀ r J z (restoreSide F u v t) := by
  have ht' : Sheet d₀ r J z (parted (parted F u) v) := prune_sheet (prune_sheet hf _) _
  refine ⟨hf.1,fun i => ⟨?_,(hf.2 i).2⟩⟩
  apply (norm_add_le _ _).trans
  have h1 := sub_nonneg.mpr ht.2
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h1,abs_of_nonneg ht.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left (ht'.2 i).1 h1)
    (mul_le_mul_of_nonneg_left (hf.2 i).1 ht.1)).trans_eq (by ring)

theorem restore_energy (F : Interaction d) (u v : Finset S) (t : ℝ) :
    energy (restoreSide F u v t) = energy (parted (parted F u) v) +
      t • (excision (parted F u) v + excision F u) := by
  have he : energy (restoreSide F u v t) = (1-t) • energy (parted (parted F u) v) + t • energy F := by
    unfold energy
    rw [Finset.smul_sum,Finset.smul_sum]
    erw [← Finset.sum_add_distrib]
    rfl
  rw [he,excision,excision,sub_smul,one_smul,smul_add,smul_sub,smul_sub]
  abel

end TwoD.B

