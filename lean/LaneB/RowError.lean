import LaneB.RowProject

/- Adapted from the accepted lane A, J4, LaneJ/Error.lean. -/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {s t u v : Finset S} {A B X Y : Alg d}

variable {T U : Alg d} {k l e f : ℝ}

/- Two positive factors, with norm control and their difference tested in
   the ideal order. No truncation of products or faithfulness required. -/
structure Estimate (s : Finset S) (k e : ℝ) (T X Y : Alg d) : Prop where
  st : Supported d s T
  sx : Supported d s X
  sy : Supported d s Y
  pt : 0 ≤ T
  px : 0 ≤ X
  py : 0 ≤ Y
  bx : X ≤ k • T
  by' : Y ≤ k • T
  upper : X-Y ≤ e • T
  lower : Y-X ≤ e • T

theorem scale_bound {a b : ℝ} (h : a ≤ b) (hp : 0 ≤ T) : a • T ≤ b • T := by
  rw [← sub_nonneg, ← sub_smul]
  exact (Matrix.nonneg_iff_posSemidef.mp hp |>.smul (sub_nonneg.mpr h)).nonneg

theorem bound_scale {a : ℝ} (h : 0 ≤ a) (hp : X ≤ Y) : a • X ≤ a • Y := by
  rw [← sub_nonneg, ← smul_sub]
  exact ((Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hp)).smul h).nonneg

theorem simple_error (h : Close e X T) :
    X-T ≤ e • T ∧ T-X ≤ e • T := by
  rw [Close,psd_iff,psd_iff,sub_smul,add_smul,one_smul] at h
  exact ⟨sub_le_iff_le_add.mpr (h.2.trans_eq (add_comm _ _)),sub_le_comm.mp h.1⟩

theorem close_error (hx : X-T ≤ e • T) (hy : T-X ≤ e • T) : Close e X T := by
  rw [Close,psd_iff,psd_iff,sub_smul,add_smul,one_smul]
  exact ⟨sub_le_comm.mp hy,(sub_le_iff_le_add.mp hx).trans_eq (add_comm _ _)⟩

theorem estimate_close (ht : Supported d s T) (hx : Supported d s X) (hp : 0 ≤ T)
    (h : Close f X T) (hf : f ≤ 1) (he : f ≤ e) : Estimate s 2 e T X T := by
  have hl := psd_iff.mp h.1
  have hu := psd_iff.mp h.2
  have he' := scale_bound he hp
  refine ⟨ht,hx,ht,hp,?_,hp,hu.trans (scale_bound (by linarith) hp),?_,
    (simple_error h).1.trans he',(simple_error h).2.trans he'⟩
  · exact le_trans (by simpa using scale_bound (sub_nonneg.mpr hf) hp) hl
  · simpa using scale_bound (by norm_num : (1:ℝ) ≤ 2) hp

theorem estimate_same (ht : Supported d s T) (hx : Supported d s X) (hp : 0 ≤ T)
    (h : Close f X T) (hf : f ≤ 1) (he : 0 ≤ e) : Estimate s 2 e T X X := by
  have h' := estimate_close ht hx hp h hf le_rfl
  have hz : X-X ≤ e • T := by simpa using scale_bound he hp
  exact ⟨ht,hx,hx,hp,h'.px,h'.px,h'.bx,h'.bx,hz,hz⟩

theorem estimate_symm (h : Estimate s k e T X Y) : Estimate s k e T Y X :=
  ⟨h.st,h.sy,h.sx,h.pt,h.py,h.px,h.by',h.bx,h.lower,h.upper⟩

theorem sep_bound (hd : Disjoint s t) (hs : Supported d s A) (ht : Supported d s T)
    (hx : Supported d t X) (hu : Supported d t U) (ha : A ≤ e • T) (hp : 0 ≤ X)
    (hT : 0 ≤ T) (hX : X ≤ k • U) (he : 0 ≤ e) : A*X ≤ (e*k) • (T*U) := by
  apply (sep_right hd hs (sup_smul e ht) hx hp ha).trans
  have h := bound_scale he (sep_left hd ht hx (sup_smul k hu) hT hX)
  rw [smul_mul_assoc, mul_smul]
  rwa [mul_smul_comm] at h

theorem estimate_mul_upper (hd : Disjoint s t) (h : Estimate s k e T A B)
    (g : Estimate t l f U X Y) (he : 0 ≤ e) (hf : 0 ≤ f) :
    A*X - B*Y ≤ (e*l+f*k) • (T*U) := by
  have h1 := sep_bound hd (sup_sub h.sx h.sy) h.st g.sx g.st h.upper g.px h.pt g.bx he
  have h2 := sep_bound hd.symm (sup_sub g.sx g.sy) g.st h.sy h.st g.upper h.py g.pt h.by' hf
  rw [((supported_prod _ _ _ _ (sup_sub g.sx g.sy) h.sy).2 hd.symm).eq,
      ((supported_prod _ _ _ _ g.st h.st).2 hd.symm).eq] at h2
  rw [add_smul,show A*X-B*Y = (A-B)*X + B*(X-Y) by rw [sub_mul,mul_sub]; abel]
  exact add_le_add h1 h2

theorem estimate_mul (hd : Disjoint s t) (h : Estimate s k e T A B)
    (g : Estimate t l f U X Y) (he : 0 ≤ e) (hf : 0 ≤ f) (hk : 0 ≤ k) :
    Estimate (s ∪ t) (k*l) (e*l+f*k) (T*U) (A*X) (B*Y) :=
  ⟨(supported_prod _ _ _ _ h.st g.st).1,(supported_prod _ _ _ _ h.sx g.sx).1,
    (supported_prod _ _ _ _ h.sy g.sy).1,sep_mul hd h.st g.st h.pt g.pt,
    sep_mul hd h.sx g.sx h.px g.px,sep_mul hd h.sy g.sy h.py g.py,
    sep_bound hd h.sx h.st g.sx g.st h.bx g.px h.pt g.bx hk,
    sep_bound hd h.sy h.st g.sy g.st h.by' g.py h.pt g.by' hk,
    estimate_mul_upper hd h g he hf,estimate_mul_upper hd (estimate_symm h) (estimate_symm g) he hf⟩

theorem mid_le (h : A ≤ T) (g : B ≤ T) : (1/2:ℝ) • (A+B) ≤ T := by
  convert bound_scale (show (0:ℝ) ≤ 1/2 by norm_num) (add_le_add h g) using 1
  module

theorem mid_pos (h : 0 ≤ A) (g : 0 ≤ B) : 0 ≤ (1/2:ℝ) • (A+B) := by
  simpa using bound_scale (show (0:ℝ) ≤ 1/2 by norm_num) (add_nonneg h g)

theorem estimate_mid (h : Estimate s k e T A B) (g : Estimate s k e T X Y) :
    Estimate s k e T ((1/2:ℝ) • (A+X)) ((1/2:ℝ) • (B+Y)) := by
  refine ⟨h.st,sup_smul _ (sup_add h.sx g.sx),sup_smul _ (sup_add h.sy g.sy),h.pt,
    mid_pos h.px g.px,mid_pos h.py g.py,mid_le h.bx g.bx,mid_le h.by' g.by',?_,?_⟩
  · convert mid_le h.upper g.upper using 1
    module
  · convert mid_le h.lower g.lower using 1
    module

theorem avg_le (n : ℕ) {X : ℕ → Alg d} (hx : ∀ i, X i ≤ T) : avg n X ≤ T := by
  have hs : ∑ i ∈ Finset.range (n+1), X i ≤ ((n:ℝ)+1) • T := by
    simpa only [Finset.sum_const,Finset.card_range,← Nat.cast_smul_eq_nsmul ℝ,
       Nat.cast_succ] using Finset.sum_le_sum (s := Finset.range (n+1)) (fun i _ => hx i)
  exact (bound_scale (by positivity : 0 ≤ ((n:ℝ)+1)⁻¹) hs).trans_eq
    (inv_smul_smul₀ (by positivity) T)

theorem estimate_avg {n : ℕ} {x y : ℕ → Alg d}
    (h : ∀ i, Estimate s k e T (x i) (y i)) :
    Close e (avg n x - avg n y + T) T := by
  apply close_error
  · rw [add_sub_cancel_right]
    simpa only [avg,Finset.sum_sub_distrib,smul_sub] using
      (avg_le n (X := fun i => x i - y i) (fun i => (h i).upper))
  · rw [show T - (avg n x - avg n y + T) = avg n y - avg n x by abel]
    simpa only [avg,Finset.sum_sub_distrib,smul_sub] using
      (avg_le n (X := fun i => y i - x i) (fun i => (h i).lower))

end TwoD.B
