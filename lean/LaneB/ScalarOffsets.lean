import LaneB.BandWindows
import LaneB.CutRows
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
set_option linter.unusedSectionVars false
open TwoD.J
variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L h r k n : ℕ} {e : Sites (Torus L)} {a : Axes (Torus L)} {o : Torus L}
  {H : ℝ}

variable {Z : Finset (Torus L)} {v : TwoD.J.Visible} {m : BandModel e Z v}

def stripped (F : Interaction d) := prune F (fun i => decide (F.supp i).Nonempty)

def cleanTerms (F : Interaction d) := ∀ i, F.supp i = ∅ → F.term i = 0

theorem stripped_clean (F : Interaction d) : cleanTerms (stripped F) := by
  intro i hi
  change F.supp i = ∅ at hi
  simp [stripped,prune,factorAt,hi]

theorem prune_clean {F : Interaction d} (hc : cleanTerms F) (u : Fin F.count → Bool) :
    cleanTerms (prune F u) := by
  intro i hi
  change factorAt (u i) • F.term i = 0
  rw [hc i hi,smul_zero]

theorem scalar_empty {A : Alg d} (ha : A.IsHermitian) (hs : Supported d ∅ A) :
    ∃ t : ℝ, A = t • 1 := by
  let x : Config d := fun i => ⟨0,d.pos i⟩
  have he : ((A x x).re:ℂ) = A x x := by
    have h := congrArg (fun U : Alg d => U x x) ha.eq
    rw [conjTranspose_apply] at h
    apply Complex.ext
    · simp
    · have hg := congrArg Complex.im h
      simp only [Complex.star_def,Complex.conj_im] at hg
      simp only [Complex.ofReal_im]
      linarith
  have hh (u : Config d) : A u u = A x x := by
    obtain ⟨B,hB⟩ := hs
    have hf : (fun i : (∅ : Finset S) => u i.val) = (fun i : (∅ : Finset S) => x i.val) := by
      funext i; exact (Finset.notMem_empty _ i.property).elim
    simp [hB,embed,hf]
  refine ⟨(A x x).re,?_⟩
  ext i j
  by_cases hij : i = j
  · subst j
    rw [hh i,Matrix.smul_apply,Matrix.one_apply_eq,Complex.real_smul,mul_one,he]
  · have hn : ¬∀ y ∉ (∅ : Finset S), i y = j y :=
      fun h => hij (funext fun y => h y (Finset.notMem_empty _))
    obtain ⟨B,hB⟩ := hs
    rw [Matrix.smul_apply,Matrix.one_apply_ne hij,smul_zero,hB,embed,Matrix.of_apply,
      ite_eq_right hn]

theorem strip_shift (F : Interaction d) : ∃ t : ℝ, energy (stripped F) = energy F + t • 1 := by
  have he (i : Fin F.count) : ∃ t : ℝ, (stripped F).term i = F.term i + t • 1 := by
    rcases (F.supp i).eq_empty_or_nonempty with h|h
    · have hs : Supported d ∅ (F.term i) := h ▸ (show Supported d (F.supp i) _ from F.localTerm i)
      obtain ⟨t,ht⟩ := scalar_empty (F.herm i) hs
      exact ⟨-t,by rw [stripped_clean F i h,ht,neg_smul,add_neg_cancel]⟩
    · exact ⟨0,by simp [stripped,prune,factorAt,h]⟩
  choose t ht using he
  refine ⟨∑ i, t i,?_⟩
  rw [energy,energy,Finset.sum_smul,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => ht i

theorem boltz_shift (A : Op ι) (x t : ℝ) :
    boltz x (A + t • 1) = Real.exp (-x*t) • boltz x A := by
  have hc : Commute A (t • 1) := (Commute.one_right _).smul_right _
  rw [boltz,smul_add,Matrix.exp_add_of_commute _ _ ((hc.smul_left _).smul_right _),
    smul_smul,← Algebra.algebraMap_eq_smul_one,← NormedSpace.algebraMap_exp_comm,
    Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one,Real.exp_eq_exp_ℝ]
  rfl

theorem scale_inverse {A : Op ι} (ha : IsUnit A) {t : ℝ} (ht : 0 < t) :
    (t • A)⁻¹ = t⁻¹ • A⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [smul_mul_assoc,mul_smul_comm,inv_l ha,smul_smul,inv_mul_cancel₀ ht.ne',one_smul]

theorem scale_close {A B : Op ι} {δ t : ℝ} (ht : 0 ≤ t) (h : Close δ A B) :
    Close δ (t • A) (t • B) := by
  constructor
  · rw [psd_iff,smul_comm]
    exact smul_le_smul_of_nonneg_left (psd_iff.mp h.1) ht
  · rw [psd_iff,smul_comm (1+δ)]
    exact smul_le_smul_of_nonneg_left (psd_iff.mp h.2) ht

theorem entrance_scale {j z y : ℕ} (R : Repair z y) (A : Op (JointSpace j z y)) (t : ℝ) :
    withEntrance R (t • A) = t • withEntrance R A := by
  have he (X : Op (Fin z)) : R.act (t • X) = t • R.act X := by
    simp only [Channel.act,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]
  ext u v
  rw [withEntrance,trOut_smul,Matrix.smul_apply,withEntrance,Matrix.of_apply,Matrix.of_apply]
  exact congrArg (fun U => U (u.1.2,u.2) (v.1.2,v.2))
    (he (Matrix.of fun m n => trOut A (u.1.1,m) (v.1.1,n)))

abbrev rescaleSplit (v : TwoD.J.Visible) (t : ℝ) : TwoD.J.Visible := { v with split := t • v.split }

theorem correct_unscale {δ t : ℝ} (ht : 0 < t) (hc : TwoD.J.Correct (rescaleSplit v t) δ) :
    TwoD.J.Correct v δ := by
  obtain ⟨R,hR⟩ := hc
  change Repair v.z v.y at R
  change Close δ (withEntrance R (t • v.split)) (t • v.split) at hR
  rw [entrance_scale] at hR
  refine ⟨R,?_⟩
  simpa only [inv_smul_smul₀ ht.ne'] using scale_close (inv_pos.mpr ht).le hR

end TwoD.B

