import LaneB.CoastEnergy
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
def Held (F : Interaction d) (w : Finset S) :=
  ∀ i, F.term i ≠ 0 → F.supp i ⊆ w

def Divides (F : Interaction d) (w : Finset S) :=
  ∀ i, F.term i ≠ 0 → F.supp i ⊆ w ∨ F.supp i ⊆ wᶜ

theorem Held.energy_support {F : Interaction d} {w : Finset S} (h : Held F w) :
    Supported d w (energy F) := by
  apply supported_sum
  intro i _
  by_cases hi : F.term i = 0
  · simpa [hi] using supported_scale (support_one d w) (0:ℝ)
  exact supported_mono (h i hi) (F.localTerm i)

theorem prune_nonzero (F : Interaction d) (a : Fin F.count → Bool) (i : Fin F.count)
    (hi : (prune F a).term i ≠ 0) : F.term i ≠ 0 ∧ a i = true := by
  constructor
  · intro h; apply hi; simp [prune,h]
  · by_contra he; apply hi; simp [prune,factorAt,he]

theorem Held.pruned {F : Interaction d} {w : Finset S} (h : Held F w)
    (a : Fin F.count → Bool) : Held (prune F a) w :=
  fun i hi => h i (prune_nonzero F a i hi).1

theorem Divides.pruned {F : Interaction d} {w : Finset S} (h : Divides F w)
    (a : Fin F.count → Bool) : Divides (prune F a) w :=
  fun i hi => h i (prune_nonzero F a i hi).1

theorem divides_parted (F : Interaction d) (w : Finset S) : Divides (parted F w) w := by
  intro i hi
  have he := (prune_nonzero F (retainSide F w) i hi).2
  simp only [retainSide,decide_eq_true_eq,breaksSet,not_not] at he
  exact he

theorem Divides.split_at {F : Interaction d} {u : Finset S} (h : Divides F u) :
    ∃ l r : Fin F.count → Bool,
      energy F = energy (prune F l) + energy (prune F r) ∧
      Held (prune F l) u ∧ Held (prune F r) uᶜ := by
  let l := fun i => decide (F.supp i ⊆ u)
  let r := fun i => !(l i)
  refine ⟨l,r,?_,?_,?_⟩
  · unfold energy
    erw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases he : l i <;> simp [prune,factorAt,r,he]
  · intro i hi
    exact of_decide_eq_true (prune_nonzero F l i hi).2
  · intro i hi
    obtain ⟨hn,hr⟩ := prune_nonzero F r i hi
    exact (h i hn).resolve_left (fun h' => by simp [r,l,h'] at hr)

theorem split_three {u v : Finset (Torus L)} (_hu : u ⊆ v) (hf : Sheet d₀ r J z F) :
    ∃ (A : Interaction e) (E Y : Alg e),
      Sheet d₀ r J z A ∧ Held A (uᶜ ∩ v) ∧
      E.IsHermitian ∧ Y.IsHermitian ∧ Supported e vᶜ E ∧ Supported e u Y ∧
      energy (parted (parted F u) v) = energy A + E + Y := by
  let D := parted (parted F u) v
  have hd : Sheet d₀ r J z D := prune_sheet (prune_sheet hf _) _
  have h₁ : Divides D u := (divides_parted F u).pruned _
  have h₂ : Divides D v := divides_parted _ _
  obtain ⟨a,b,h₃,ha,hb⟩ := h₁.split_at
  obtain ⟨c,g,h₄,hc,hg⟩ := (h₂.pruned b).split_at
  refine ⟨prune (prune D b) c,energy (prune (prune D b) g),energy (prune D a),
    prune_sheet (prune_sheet hd b) c,?_,energy_hermitian _,energy_hermitian _,
    hg.energy_support,ha.energy_support,?_⟩
  · exact fun i hi => Finset.subset_inter ((hb.pruned c) i hi) (hc i hi)
  · change energy D = _
    rw [h₃,h₄,add_comm]

theorem split_zone {F : Interaction d} {u w : Finset S} (hf : Held F w) :
    ∃ X Y : Alg d, energy (parted F u) = X+Y ∧ X.IsHermitian ∧ Y.IsHermitian ∧
      Supported d uᶜ X ∧ Supported d u Y ∧ Supported d w X ∧ Supported d w Y := by
  obtain ⟨a,b,he,ha,hb⟩ := (divides_parted F u).split_at
  have hd : Held (parted F u) w := hf.pruned _
  exact ⟨_,_,he.trans (add_comm _ _),energy_hermitian _,energy_hermitian _,hb.energy_support,
    ha.energy_support,(hd.pruned b).energy_support,(hd.pruned a).energy_support⟩

end TwoD.B

