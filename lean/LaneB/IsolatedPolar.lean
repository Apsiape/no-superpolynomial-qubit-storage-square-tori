import LaneB.ExitFree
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

theorem commute_inverse {A B : Op ι} (hb : IsUnit B) (hc : Commute A B) :
    Commute A B⁻¹ := by
  show A*B⁻¹ = B⁻¹*A
  calc
    _ = B⁻¹*B*A*B⁻¹ := by rw [inv_l hb,one_mul]
    _ = _ := by rw [mul_assoc B⁻¹,← hc.eq,mul_assoc,mul_assoc,inv_r hb,mul_one]

theorem commute_boltz {X A : Op ι} (hc : Commute X A) (t : ℝ) :
    Commute X (boltz t A) := (hc.symm.smul_left (-t)).exp_left.symm

theorem boltz_pair {A B : Op ι} (h : Commute A B) (t : ℝ) :
    boltz t (A+B) = boltz t A * boltz t B := by
  rw [boltz,smul_add]
  exact Matrix.exp_add_of_commute _ _ ((h.smul_left _).smul_right _)

theorem log_comm {X A W : Op ι} (ha : A.IsHermitian) (hw : W.IsHermitian)
    (hc : Commute X A) (hd : Commute X W) : Commute X (zLog (dressed A W)) := by
  have he := commute_boltz hc (1/2)
  have h : Commute X (zGram (dressed A W)) := by
    rw [zGram,dressed,conjTranspose_mul,hw.eq,(boltz_herm ha _).eq]
    exact (he.mul_right hd).mul_right (hd.mul_right he)
  exact (h.symm.cfc_real Real.log).symm

theorem zroot_half (A : Op ι) : zRoot A = boltz (-(1/2)) (zLog A) := by
  rw [zRoot,show (1:ℂ)/2 = ↑((1:ℝ)/2) by norm_num,ce_real]

theorem polar_comm {X A W : Op ι} (ha : A.IsHermitian) (hw : W.IsHermitian)
    (hc : Commute X A) (hd : Commute X W) : Commute X (zPolar (dressed A W)) := by
  apply Commute.mul_right
  · apply commute_inverse (zRoot_pd _).isUnit
    rw [zroot_half]
    exact commute_boltz (log_comm ha hw hc hd) _
  · exact (commute_boltz hc _).mul_right hd

theorem log_split {A B W : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hw : W.IsHermitian) (hu : IsUnit W) (hc : Commute A B) (hd : Commute A W) :
    zLog (dressed (A+B) W) = -A + zLog (dressed B W) := by
  have h := log_comm hb hw hc hd
  have he : zGram (dressed (A+B) W) =
      NormedSpace.exp (-A + zLog (dressed B W)) := by
    rw [Matrix.exp_add_of_commute _ _ h.neg_left,
      show NormedSpace.exp (-A) = boltz 1 A by simp [boltz],
      show NormedSpace.exp (zLog (dressed B W)) = zGram (dressed B W) from
        CFC.exp_log _ (zGram_pos (dressed_unit hb hu)),
      show dressed (A+B) W = boltz (1/2) A * dressed B W by
        rw [dressed,boltz_pair hc,mul_assoc,dressed],
      zGram,conjTranspose_mul,(boltz_herm ha _).eq,← mul_assoc, mul_assoc _ (dressed B W),
      ← zGram,← boltz_sq 1 A]
    have hz : Commute (boltz (1/2) A) (zGram (dressed B W)) := by
      have h' : Commute A (zGram (dressed B W)) := by
        rw [zGram,dressed,conjTranspose_mul,hw.eq,(boltz_herm hb _).eq]
        have ht := commute_boltz hc (1/2)
        exact (ht.mul_right hd).mul_right (hd.mul_right ht)
      exact (commute_boltz h'.symm _).symm
    rw [mul_assoc,← hz.eq,← mul_assoc]
  rw [zLog,he,CFC.log_exp _ (show IsSelfAdjoint (-A + zLog (dressed B W)) from
    ha.neg.add (zLog_herm _))]

theorem polar_split {A B W : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hw : W.IsHermitian) (hu : IsUnit W) (hc : Commute A B) (hd : Commute A W) :
    zPolar (dressed (A+B) W) = zPolar (dressed B W) := by
  have h : zRoot (dressed (A+B) W) = boltz (1/2) A * zRoot (dressed B W) := by
    rw [zroot_half,zroot_half,log_split ha hb hw hu hc hd,
      boltz_pair (log_comm hb hw hc hd).neg_left]
    simp [boltz]
  rw [zPolar,h,Matrix.mul_inv_rev,show dressed (A+B) W = boltz (1/2) A * dressed B W by rw [dressed,boltz_pair hc,mul_assoc,dressed],
    mul_assoc,← mul_assoc (boltz (1/2) A)⁻¹,inv_l (boltz_pd ha _).isUnit,one_mul]
  rfl

theorem apart_energy (F : Interaction d) (s : Finset S) :
    ∃ A B : Alg d, energy (parted F s) = A+B ∧ A.IsHermitian ∧ B.IsHermitian ∧
      Supported d s A ∧ Supported d sᶜ B := by
  let l := fun i => decide (F.supp i ⊆ s)
  let u := fun i => decide (¬F.supp i ⊆ s ∧ F.supp i ⊆ sᶜ)
  refine ⟨energy (prune F l),energy (prune F u),?_,energy_hermitian _,energy_hermitian _,?_,?_⟩
  · unfold energy
    simp only [parted,prune]
    erw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hl : F.supp i ⊆ s <;> by_cases hr : F.supp i ⊆ sᶜ <;>
      simp [retainSide,breaksSet,l,u,hl,hr,factorAt]
  · apply supported_sum
    intro i _
    by_cases hi : F.supp i ⊆ s
    · exact supported_mono hi ((prune F l).localTerm i)
    · have hz := supported_scale (support_one d s) (0:ℝ)
      simpa [prune,factorAt,l,hi] using hz
  · apply supported_sum
    intro i _
    by_cases hi : F.supp i ⊆ sᶜ
    · exact supported_mono hi ((prune F u).localTerm i)
    · have hz := supported_scale (support_one d sᶜ) (0:ℝ)
      simpa [prune,factorAt,u,hi] using hz

end TwoD.B

