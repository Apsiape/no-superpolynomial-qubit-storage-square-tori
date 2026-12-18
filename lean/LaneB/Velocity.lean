import LaneB.Paths
import LaneB.Distance
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

theorem supported_scale {s : Finset S} {A : Alg d} (h : Supported d s A) (c : ℝ) :
    Supported d s (c • A) :=
  support_iff_miss.mpr fun x hx i j => (support_iff_miss.mp h x hx i j).smul_left c

def scaled (h : Interaction d) (a : ℝ) : Interaction d where
  count := h.count
  supp := h.supp
  term := fun i => a • h.term i
  herm := fun i => (h.herm i).smul (show IsSelfAdjoint a by simp [IsSelfAdjoint])
  localTerm := fun i => supported_scale (h.localTerm i) a

theorem scaled_energy (h : Interaction d) (a : ℝ) :
    energy (scaled h a) = a • energy h := by rw [energy,energy,Finset.smul_sum]; rfl

theorem influence_bound {x : S} {m : ℕ} (hm : d.dim x ≤ m) (X : Alg d) :
    influence x X ≤ 2 * (m:ℝ)^2 * ‖X‖ := by
  have he (a b : Local d x) : ‖bracket (unitAt d x a b) X‖ ≤ 2 * ‖X‖ := by
    apply (bracket_norm _ _).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact mul_le_of_le_one_right (by norm_num) (unit_norm x a b)
  unfold influence
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => he a b).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Local, Fintype.card_fin, nsmul_eq_mul]
  calc
    _ = 2 * (d.dim x : ℝ)^2 * ‖X‖ := by ring
    _ ≤ _ := by gcongr

theorem influence_zero {s : Finset S} {X : Alg d} (h : Supported d s X)
    {x : S} (hx : x ∉ s) : influence x X = 0 := by
  have h0 (a b : Local d x) : bracket (unitAt d x a b) X = 0 := by
    rw [bracket,(support_iff_miss.mp h x hx a b).eq,sub_self]
  simp [influence,h0]

theorem weighted_initial {s : Finset S} {X : Alg d} (h : Supported d s X)
    (w : S → ℝ) (hw : ∀ x ∈ s, w x = 1) {m : ℕ} (hm : ∀ x, d.dim x ≤ m) :
    weighted w X ≤ 2 * (m:ℝ)^2 * s.card * ‖X‖ := by
  rw [weighted,← Finset.sum_subset (Finset.subset_univ s)
    (fun x _ hx => by rw [influence_zero h hx,mul_zero])]
  calc
    _ ≤ ∑ _x ∈ s, 2 * (m:ℝ)^2 * ‖X‖ := by
      apply Finset.sum_le_sum
      intro x hx
      rw [hw x hx, one_mul]
      exact influence_bound (hm x) _
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; ring

theorem weighted_truncate {w : S → ℝ} (hw : ∀ x, 0 ≤ w x) (s : Finset S)
    (k : ℝ) (hk : 0 ≤ k) (h : ∀ x ∈ s, k ≤ w x) (X : Alg d) :
    k * ‖X - averageOut s X‖ ≤ weighted w X := by
  apply (mul_le_mul_of_nonneg_left (avg_dist _ _) hk).trans
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_right (h x hx)
    (influence_nn x X))).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ s) (fun x _ _ => mul_nonneg (hw x) (influence_nn x X)))

def speed (b : Bounds) (q r : ℝ) :=
  b.I₀ * (b.m₀ * (Real.exp (q*r) * (4 * (b.d₀:ℝ)^2 * b.J₀)))

theorem velocity_general {h : Interaction d} {w : S → ℝ} (hw : ∀ x, 0 ≤ w x)
    {b : Bounds} (hb : Bounded b 1 h) {q r : ℝ}
    (hm : ∀ i, ∀ y ∈ h.supp i, ∀ x ∈ h.supp i, w x ≤ Real.exp (q*r) * w y) :
    Velocity h w (speed b q r) := by
  intro y
  have hj : 0 ≤ b.J₀ := zero_le_one.trans b.hJ
  have hy := hw y
  let R := Real.exp (q*r) * (4 * (b.d₀:ℝ)^2 * b.J₀)
  have hr : 0 ≤ R := by unfold R; positivity
  have hi (i : Fin h.count) (hi : y ∈ h.supp i) :
      (∑ x, w x * flux h x i) ≤ b.m₀ * R * w y := by
    have hn : ‖h.term i‖ ≤ b.J₀ := by simpa using (hb.2 i).2
    rw [← Finset.sum_subset (Finset.subset_univ (h.supp i))
      (fun x _ hx => by simp [flux,hx])]
    calc
      _ ≤ ∑ _x ∈ h.supp i, R * w y := by
        apply Finset.sum_le_sum
        intro x hx
        rw [flux,ite_eq_left hx]
        have hd : (d.dim x : ℝ) ≤ b.d₀ := by exact_mod_cast (hb.1 x).1
        apply (mul_le_mul (hm i y hi x hx)
          (show 4*(d.dim x:ℝ)^2 * ‖h.term i‖ ≤ 4*(b.d₀:ℝ)^2 * b.J₀ by gcongr)
          (by positivity) (by positivity)).trans_eq
        unfold R; ring
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul,mul_assoc (b.m₀ : ℝ)]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hb.2 i).1) (mul_nonneg hr hy)
  refine (Finset.sum_le_sum fun i hi' => hi i (Finset.mem_filter.mp hi').2).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  change (incidence h y : ℝ) * _ ≤ (b.I₀ * (b.m₀ * R)) * w y
  rw [mul_assoc (b.I₀ : ℝ)]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hb.1 y).2) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hr) hy)

variable {L : ℕ} {e : Sites (Torus L)} {d₀ z : ℕ} {r J : ℝ}

theorem scaled_sheet {h : Interaction e} (hh : Sheet d₀ r J z h) {a : ℝ} (ha : |a| ≤ 1) :
    Sheet d₀ r J z (scaled h a) := by
  refine ⟨hh.1,fun i => ⟨?_,(hh.2 i).2⟩⟩
  change ‖a • h.term i‖ ≤ J
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans (hh.2 i).1

theorem velocity_sheet {h : Interaction e} (hh : Sheet d₀ r J z h)
    (s : Finset (Torus L)) {q : ℝ} (hq : 0 ≤ q) :
    Velocity h (spatial s q) (speed (boxBounds 2 d₀ r J z 1) q r) := by
  apply velocity_general (fun x => (Real.exp_pos _).le) (sheet_bounded one_pos hh)
  exact fun i y hy x hx => spatial_mul s hq ((hh.2 i).2 y hy x hx)

end TwoD.B
