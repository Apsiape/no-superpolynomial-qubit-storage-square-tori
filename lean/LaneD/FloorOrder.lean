import LaneD.RecordSplit
import LaneB.CoastAnnulus
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

variable {τ : Type} [Fintype τ] [DecidableEq τ]
variable {L h k n m d₀ z : ℕ} {e : Sites (Torus L)} {s : Finset (Torus L)}
  {r J β : ℝ} {F : Interaction e}
variable {b : CoastParams} {p : Coast s b.span ⌈b.range⌉₊ h k}
  {q : Config e ≃ (ι × κ)} {P Y : Op ι} {W : Op (ι × κ)}

def CoversMass (a : ℝ) (X Y : Op ι) := (1-a) • X ≤ Y

variable {X D T : Op ι} {a y x : ℝ}

theorem CoversMass.weaken (hx : 0 ≤ X) (he : CoversMass a X D) (hy : a ≤ y) :
    CoversMass y X D :=
  (smul_le_smul_of_nonneg_right (sub_le_sub_left hy 1) hx).trans he

theorem CoversMass.chain (hx : 0 ≤ X) (ha : 0 ≤ a) (hy : 0 ≤ y)
    (ht : 0 ≤ T) (he : CoversMass a X D) (hf : CoversMass y D T) : CoversMass (a+y) X T := by
  by_cases h : y ≤ 1
  · have h1 := smul_le_smul_of_nonneg_left he (sub_nonneg.mpr h)
    change (1-y) • ((1-a) • X) ≤ (1-y) • D at h1
    rw [smul_smul] at h1
    exact (smul_le_smul_of_nonneg_right (by nlinarith : 1-(a+y) ≤ (1-y)*(1-a)) hx).trans
      (h1.trans hf)
  · exact (smul_nonpos_of_nonpos_of_nonneg (by linarith : 1-(a+y) ≤ 0) hx).trans ht

theorem CoversMass.pullback (he : CoversMass a X D) (M : Op ι) :
    CoversMass a (amp M X) (amp M D) := by
  have hh := amp_mono M he
  rw [mul_smul_comm,smul_mul_assoc] at hh
  exact hh

theorem CoversMass.tensor (he : CoversMass a X D) :
    CoversMass a (liftR κ X) (liftR κ D) := by
  have hh := lift_mono (κ := κ) he
  change liftR κ ((1-a) • X) ≤ _ at hh
  rwa [liftR,smul_kronecker] at hh

theorem CoversMass.push {I : Type} [Fintype I] (he : CoversMass a X D) (V : I → Matrix κ ι ℂ) :
    CoversMass a (pushState V X) (pushState V D) := by
  have hh := push_mono V he
  simpa only [CoversMass,pushState,Finset.smul_sum,Matrix.mul_smul,Matrix.smul_mul] using hh

theorem CoversMass.within (he : CoversMass a X D) (hx : IsState X) (hd : IsState D) (ha : 0 ≤ a) :
    Within (2*a) D X := by
  intro T ht
  have hp := mass_mul_abs (sub_nonneg.mpr he) ht
  have hq := mass_mul_abs hx.1.nonneg ht
  have hx' : mass X = 1 := by simp [mass,hx.2]
  have hd' : mass D = 1 := by simp [mass,hd.2]
  have hm (A B : Op ι) : mass (A-B) = mass A - mass B := by simp [mass]
  rw [sub_mul,smul_mul_assoc,hm,hm,mass_smul,mass_smul,hx',hd'] at hp
  rw [hx'] at hq
  rw [sub_mul,hm]
  rw [abs_le] at hp hq ⊢
  constructor <;> nlinarith

theorem CoversMass.of_upper (hx : 0 ≤ X) (hd : 0 ≤ D) (h : X ≤ (1+a) • D) :
    CoversMass a X D := by
  by_cases h1 : a ≤ 1
  · have h2 := smul_le_smul_of_nonneg_left h (sub_nonneg.mpr h1)
    rw [smul_smul] at h2
    exact h2.trans (smul_le_of_le_one_left hd (by nlinarith [sq_nonneg a]))
  · exact (smul_nonpos_of_nonpos_of_nonneg (by linarith : 1-a ≤ 0) hx).trans hd

theorem CoversMass.of_reduced {C D : Op (ι × κ)} (ha : 0 ≤ a) (hb : 0 ≤ y)
    (hd : 0 ≤ D) (hr : Close y (amp C (liftR κ (trOut D))) D) :
    CoversMass (y+a) D (pushState (reduced a C) D) := by
  have h₁ : CoversMass y D (pushState (discardCols C) D) := by
    rw [discard_push]
    exact psd_iff.mp hr.1
  have h₂ : CoversMass a (pushState (discardCols C) D) (pushState (reduced a C) D) := by
    apply of_upper (push_pos _ hd) (push_pos _ hd)
    rw [reduced,scaled_push (by positivity),smul_smul,mul_inv_cancel₀ (by positivity),one_smul]
  exact chain hd hb ha (push_pos _ hd) h₁ h₂

end TwoD.D
