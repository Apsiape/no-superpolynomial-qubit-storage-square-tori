import LaneJ.Radius
import LaneJ.LocalOrder

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {S : Type} [Fintype S] [DecidableEq S] {a : Axes S} {d : Sites S}
variable {h r k i s j : ℕ} {e : Track} {w : Removal} {X Y : Alg d}
variable {A B C M N t : ℝ} {D : Drive d}
open Real
set_option maxHeartbeats 1700000
variable {T : Trial d} {m : Auxiliary d} {F G₀ P Z : Alg d}

open Set
variable {p : Front d} {Y₁ Y₂ : ℝ → Alg d}


theorem path_unit (hh : Motion Y₁ Y₂) (ht : t ∈ Icc (0:ℝ) 1) : IsUnit (Y₂ t) :=
  IsUnit.of_mul_eq_one _ (hh.unit t ht).1

theorem unit_neighborhood (hh : Motion Y₁ Y₂) (ht : t ∈ Icc (0:ℝ) 1) :
    ∀ᶠ u in 𝓝 t, IsUnit (Y₂ u) :=
  (hh.forwardEq t ht).continuousAt.eventually (Units.isOpen.eventually_mem (path_unit hh ht))

theorem rotation_inv (h : rotation X) : X⁻¹ = Xᴴ :=
  Matrix.inv_eq_left_inv h.2

theorem moved_ode {J K V W : ℝ → Alg d} (hv : Motion J V) (hw : Motion K W)
    (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun u => (V u)⁻¹*W u)
      (((V t)⁻¹*(K t-J t)*V t)*((V t)⁻¹*W t)) t := by
  have hd := (hv.reverseEq t ht).mul (hw.forwardEq t ht)
  convert hd using 1
  rw [mul_assoc,← mul_assoc (V t),inv_right (path_unit hv ht),one_mul]
  noncomm_ring

theorem reversed_ode {J K V W : ℝ → Alg d} (hv : Motion J V) (hw : Motion K W)
    (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun u => (W u)⁻¹*V u)
      (-((W t)⁻¹*V t*((V t)⁻¹*(K t-J t)*V t))) t := by
  have hd := (hw.reverseEq t ht).mul (hv.forwardEq t ht)
  convert hd using 1
  rw [mul_assoc ((W t)⁻¹),← mul_assoc (V t),← mul_assoc (V t),
    inv_right (path_unit hv ht),one_mul]
  noncomm_ring

theorem partial_motion (hd : FrontData a h r k A B F T m p) :
    Motion (transported p) (fun t => (p.far t)⁻¹*p.retained t) where
  start := by rw [hd.far.start,hd.whole.start,unit_inv_one,one_mul]
  unit t ht := by
    obtain ⟨h₁,h₂⟩ := hd.far.unit t ht
    obtain ⟨h₃,h₄⟩ := hd.whole.unit t ht
    rw [rotation_inv (hd.far.unit t ht),rotation,conjTranspose_mul,conjTranspose_conjTranspose]
    constructor
    · rw [mul_assoc,← mul_assoc (p.retained t),h₃,one_mul,h₂]
    · rw [mul_assoc,← mul_assoc (p.far t),h₁,one_mul,h₄]
  forwardEq t ht := by
    have hm := moved_ode hd.far hd.whole ht
    rw [add_sub_cancel_left] at hm
    exact hm
  reverseEq t ht := by
    have hm := reversed_ode hd.far hd.whole ht
    rw [add_sub_cancel_left] at hm
    rw [reverse_rel (path_unit hd.far ht) (path_unit hd.whole ht)]
    refine hm.congr_of_eventuallyEq ?_
    filter_upwards [unit_neighborhood hd.far ht, unit_neighborhood hd.whole ht] with u hv hw
    exact reverse_rel hv hw

theorem projected_at (hd : FrontData a h r k A B F T m p) (ht : t ∈ Icc (0:ℝ) 1) :
    Supported d (nearPatch a r k) (p.near t) := by
  obtain ⟨M,hM⟩ := hd.bounded
  let V := fun u => p.near (t*u)
  let H := fun u => t • p.project (transported p (t*u))
  have hv : V 0 = 1 := by simp [V,hd.near.start]
  have hm : ∀ u ∈ Icc (0:ℝ) 1, t*u ∈ Icc (0:ℝ) 1 := fun _ hu =>
    ⟨mul_nonneg ht.1 hu.1,(mul_le_of_le_one_left hu.1 ht.2).trans hu.2⟩
  have h1 : ∀ u ∈ Icc (0:ℝ) 1, ‖H u‖ ≤ max 1 M := by
    intro u hu
    unfold H
    rw [norm_smul,Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans
      ((hM _ (hm u hu)).trans (le_max_right ..))
  have h2 : ∀ u ∈ Icc (0:ℝ) 1, HasDerivAt V (act false (H u) (V u)) u := by
    intro u hu
    have hj := (hd.near.forwardEq _ (hm u hu)).scomp u ((hasDerivAt_id' u).const_mul t)
    simpa only [V,H,Function.comp_def,mul_one,Matrix.smul_mul,act,Bool.false_eq_true,ite_false] using hj
  have h3 := ode_mark (s := nearPatch a r k) hv h2 h1 (le_max_left ..) (le_refl (0:ℝ))
    (fun u hu => ⟨H u,sup_smul _ (hd.onto _),h1 u hu,by simp⟩)
  simp only [mul_zero,zero_mul,V,mul_one] at h3
  have he := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h3 (norm_nonneg _)))
  rw [he]; exact keep_support ..

end TwoD.J
