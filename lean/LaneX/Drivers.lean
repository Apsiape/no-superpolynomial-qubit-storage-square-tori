import LaneX.Radius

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
set_option maxHeartbeats 140000

variable {I : Type} [Fintype I]

def collect (s : I → Finset S) (X : I → Alg d)
    (hh : ∀ i, (X i).IsHermitian) (hs : ∀ i, Supported d (s i) (X i)) : Interaction d where
  count := Fintype.card I
  supp := fun i => s ((Fintype.equivFin I).symm i)
  term := fun i => X ((Fintype.equivFin I).symm i)
  herm := fun _ => hh _
  localTerm := fun _ => hs _

theorem collect_velocity {s : I → Finset S} {X : I → Alg d}
    (hh : ∀ i, (X i).IsHermitian) (hs : ∀ i, Supported d (s i) (X i))
    {w : S → ℝ} {K : ℝ}
    (hf : ∀ y, (∑ i, if y ∈ s i then
      ∑ x, w x * (if x ∈ s i then 4*(d.dim x:ℝ)^2 * ‖X i‖ else 0) else 0) ≤ K * w y) :
    Velocity (collect s X hh hs) w K := by
  intro y
  rw [Finset.sum_filter]
  refine le_trans (le_of_eq ?_) (hf y)
  exact Equiv.sum_comp (Fintype.equivFin I).symm (fun i => if y ∈ s i then
    ∑ x, w x * (if x ∈ s i then 4*(d.dim x:ℝ)^2 * ‖X i‖ else 0) else 0)

abbrev Indices (F : Interaction e) := Fin (L+1) × Fin F.count

def rangeAt (F : Interaction e) (i : Indices F) := ballOn (F.supp i.2) i.1.val

structure ShellLaw (F : Interaction e) (X : Indices F → Alg e) (C q : ℝ) : Prop where
  skew : ∀ i, (X i)ᴴ = -X i
  localize : ∀ i, Supported e (rangeAt F i) (X i)
  size : ∀ i, ‖X i‖ ≤ C * exp (-(2*q+5)*i.1.val)

theorem velocity_bound (hs : Sheet d₀ r J z F) (hq : 0 ≤ q) (hc : 0 ≤ C)
    {X : Indices F → Alg e} (hx : ShellLaw F X C q)
    (s : Finset (Torus L)) (y : Torus L) :
    (∑ i : Indices F, if y ∈ rangeAt F i then
      ∑ x, spatial s q x * (if x ∈ rangeAt F i then 4*(e.dim x:ℝ)^2 * ‖X i‖ else 0)
      else 0) ≤ fan d₀ r z C q * spatial s q y := by
  have hy : 0 ≤ spatial s q y := (exp_pos _).le
  have hi : 0 ≤ intensity d₀ r C q := by unfold intensity; positivity
  rw [Fintype.sum_prod_type]
  refine le_trans ?_ (density_sum d₀ r z hc hy q (L+1))
  apply Finset.sum_le_sum
  intro j _
  rw [← Finset.sum_filter]
  let Y := (countBox r j.val:ℝ) * (intensity d₀ r C q * exp (-5*j.val)) * spatial s q y
  apply (Finset.sum_le_sum (g := fun _ => Y) ?_).trans
  · rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (shell_heads hs y j.val)) (by unfold Y; positivity)
  · intro i hi'
    have h' := (Finset.mem_filter.mp hi').2
    refine flux_box (e := e) (q := q) (w := spatial s q) (fun x => (exp_pos _).le) h' (fun x => (hs.1 x).1)
      (area_le (ball_width hs i j.val)) hc ?_ (hx.size (j,i))
    intro x ht
    apply spatial_mul s hq
    exact_mod_cast ball_width hs i j.val y h' x ht

theorem velocity_witness (hs : Sheet d₀ r J z F) (hq : 0 ≤ q) (hc : 0 ≤ C)
    {X : Indices F → Alg e} (hx : ShellLaw F X C q) (s : Finset (Torus L)) :
    ∃ D : Interaction e, Velocity D (spatial s q) (fan d₀ r z C q) ∧
      Complex.I • energy D = ∑ i, X i := by
  let Y := fun i => (-Complex.I) • X i
  have hh (i) : (Y i).IsHermitian := by
    simp [Y,Matrix.IsHermitian,conjTranspose_smul,hx.skew]
  have hy (i) : Supported e (rangeAt F i) (Y i) :=
    support_iff_miss.mpr fun x h a b => (support_iff_miss.mp (hx.localize i) x h a b).smul_left _
  refine ⟨collect _ _ hh hy,collect_velocity hh hy ?_,?_⟩
  · intro y
    simpa only [Y,norm_smul,norm_neg,Complex.norm_I,one_mul] using velocity_bound hs hq hc hx s y
  · have he : energy (collect _ _ hh hy) = ∑ i, Y i :=
      Equiv.sum_comp (Fintype.equivFin (Indices F)).symm Y
    rw [he,Finset.smul_sum]
    simp only [Y,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]

def rapid (F : Interaction e) (q C : ℝ) (H : ℝ → Alg e) :=
  ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ X, ShellLaw F X C q ∧ H t = ∑ i, X i

theorem rapid_weight (hs : Sheet d₀ r J z F) (hq : 0 ≤ q) (hc : 0 ≤ C)
    {H : ℝ → Alg e} (hc' : Continuous H) (hr : rapid F q C H)
    (s : Finset (Torus L)) (X : Alg e) :
    weighted (spatial s q) (TwoD.B.transported H X 1) ≤
      weighted (spatial s q) X * exp (fan d₀ r z C q) := by
  have hv : ∀ u ∈ Set.Ioo (0:ℝ) 1, u ∉ (∅ : Finset ℝ) → ∃ D : Interaction e,
      Velocity D (spatial s q) (fan d₀ r z C q) ∧
      HasDerivAt (TwoD.B.transported H X) (Complex.I • bracket (energy D) (TwoD.B.transported H X u)) u := by
    intro u hu _
    obtain ⟨Y,hy,he⟩ := hr u (Set.Ioo_subset_Icc_self hu)
    obtain ⟨D,hd,hD⟩ := velocity_witness hs hq hc hy s
    refine ⟨D,hd,?_⟩
    have hu' := transported_deriv hc' X u
    rw [he,← hD,bracket,smul_mul_assoc,mul_smul_comm,← smul_sub] at hu'
    exact hu'
  have hw : ∀ x, 0 ≤ spatial s q x := fun x => (exp_pos _).le
  simpa only [transported_zero,sub_zero,mul_one] using
    weighted_growth zero_le_one (transported_cont hc' X).continuousOn _ hw ∅ hv

end TwoD.X
