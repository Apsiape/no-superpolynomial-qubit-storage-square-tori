import LaneB.RimGenerator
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
variable {b : CoastParams} {p : CoastLine s b.span ⌈b.range⌉₊ k}
def clipA (u v : CoastLine s m n k) (K X Y : Alg e) :=
  clippedGen u K (X+Y) X 0 + clippedGen v K (X+Y) Y 0

def clipB (u : CoastLine s m n k) (K V X : Alg e) := -clippedGen u K V X (1/2)

structure Retained (b : CoastParams) (k : ℕ) (w : Finset S) (A : Alg d) : Prop where
  supp : Supported d w A
  unit : IsUnit A
  norm : ‖A‖ ≤ b.weight k
  inv : ‖A⁻¹‖ ≤ b.weight k

theorem retain_flow {K V X : Alg e} (hk : K.IsHermitian) (hv : V.IsHermitian)
    (hx : RimTerms (b := b) p X) :
    Retained b k p.belt (rightFlow (clipB p K V X) 1) := by
  have hc : Continuous (clipB p K V X) := (clipped_cont hk hv p X (by norm_num)).neg
  have hh : 0 ≤ b.loss*k := mul_nonneg b.loss_nn (Nat.cast_nonneg _)
  have hm (t : ℝ) (_ : t ∈ Set.uIcc (0:ℝ) 1) : ‖clipB p K V X t‖ ≤ b.loss*k :=
    clipped_norm hk hv hx.size p t
  refine ⟨reflected_supported hc (fun t => ?_) _,right_unit hc _,?_,?_⟩
  · exact support_iff_miss.mpr fun x h a c =>
      (support_iff_miss.mp (clipped_support p K V X (1/2) t) x h a c).neg_left
  · simpa only [abs_one,mul_one,CoastParams.weight] using (flow_norm hh hm).2
  · simpa only [abs_one,mul_one,CoastParams.weight] using (inverse_norm hc hh hm).2

variable {u v : CoastLine s b.span ⌈b.range⌉₊ k} {K X Y : Alg e}

theorem rim_left (hk : K.IsHermitian) (hx : RimTerms (b := b) u X)
    (hy : RimTerms (b := b) v Y)
    (hs : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ F : Interaction e, b.valid F ∧ K+t • (X+Y) = energy F)
    (hb : b.load k ≤ 1) :
    let U := leftFlow (clipA u v K X Y)
    U 1 ∈ Matrix.unitaryGroup (Config e) ℂ ∧ Supported e (u.belt ∪ v.belt) (U 1) ∧
    ‖leftFlow (genA K (X+Y)) 1 - U 1‖ ≤ b.err k := by
  intro U
  have hv := hx.herm.add hy.herm
  have hc : Continuous (clipA u v K X Y) :=
    (clipped_cont hk hv u X (by norm_num)).add (clipped_cont hk hv v Y (by norm_num))
  have hu (t) : U t ∈ Matrix.unitaryGroup (Config e) ℂ := by
    apply left_unitary hc
    intro r
    simp only [clipA,Pi.add_apply,conjTranspose_add,clipped_skew hk hv hx.herm,
      clipped_skew hk hv hy.herm,neg_add]
  refine ⟨hu _,left_supported hc (fun t => ?_) _,?_⟩
  · have h₁ := supported_mono (Finset.subset_union_left (s₂ := v.belt))
      (clipped_support u K (X+Y) X 0 t)
    have h₂ := supported_mono (Finset.subset_union_right (s₁ := u.belt))
      (clipped_support v K (X+Y) Y 0 t)
    exact support_iff_miss.mpr fun x h a c => (support_iff_miss.mp h₁ x h a c).add_left
      (support_iff_miss.mp h₂ x h a c)
  have ht (t) (ht : t ∈ Set.uIcc (0:ℝ) 1) :
      ‖genA K (X+Y) t - clipA u v K X Y t‖ ≤ b.load k := by
    rw [Set.uIcc_of_le zero_le_one] at ht
    obtain ⟨F,hf,he⟩ := hs t ht
    rw [genA,generator_A (segment_herm hk hv t)]
    exact (clipped_sum hx hy (Or.inl rfl) hf he).trans (b.pays k).1
  apply (unitary_compare hc (genA_cont hk hv) (b.load_nn _) hu ht).1.trans
  rw [abs_one,mul_one]
  exact exp_small (b.load_nn k) hb

theorem clipB_support (p : CoastLine s m n k) (K V X : Alg e) (t : ℝ) :
    Supported e p.belt (clipB p K V X t) :=
  support_iff_miss.mpr fun x h a c =>
      (support_iff_miss.mp (clipped_support p K V X (1/2) t) x h a c).neg_left

theorem rim_right (hk : K.IsHermitian) (hx : RimTerms (b := b) u X)
    (hy : RimTerms (b := b) v Y) (hd : Disjoint u.belt v.belt)
    (hs : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ F : Interaction e, b.valid F ∧ K+t • (X+Y) = energy F)
    (hb : b.load k ≤ 1) :
    ∃ L R : Alg e, Retained b k u.belt L ∧ Retained b k v.belt R ∧
      ‖rel (L*R) (rightFlow (genB K (X+Y)) 1) - 1‖ ≤ b.err k := by
  let A := clipB u K (X+Y) X
  let B := clipB v K (X+Y) Y
  have hv := hx.herm.add hy.herm
  have ha : Continuous A := (clipped_cont hk hv u X (by norm_num)).neg
  have hc : Continuous B := (clipped_cont hk hv v Y (by norm_num)).neg
  refine ⟨_,_,retain_flow hk hv hx,retain_flow hk hv hy,?_⟩
  rw [← right_split ha hc (clipB_support _ _ _ _) (clipB_support _ _ _ _) hd]
  have hl : 0 ≤ 2*(b.loss*k) := by have := b.loss_nn; positivity
  refine reflected_error (ha.add hc) (genB_cont hk hv) hl
    (mul_nonneg zero_le_two (b.tail_nn k)) hb ?_ ?_ ?_
  · intro t _
    rw [Pi.add_apply,two_mul]
    exact (norm_add_le _ _).trans (add_le_add (clipped_norm hk hv hx.size u _)
      (clipped_norm hk hv hy.size v _))
  · intro t ht
    obtain ⟨F,hf,he⟩ := hs t ht
    simp only [genB,generator_B (segment_herm hk hv t),Pi.add_apply,A,B,clipB,Pi.neg_apply,
      ← neg_add,← neg_sub',norm_neg]
    exact clipped_sum hx hy (Or.inr rfl) hf he
  · rw [two_mul,Real.exp_add,← pow_two]
    exact (b.pays k).2.1

end TwoD.B

