import LaneD.Rates
import LaneD.Dissipation
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {S : Type} [Fintype S] [DecidableEq S] {e : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

theorem markov_add {L M : Op ι → Op ι} (hl : Markov L) (hm : Markov M) :
    Markov (fun X => L X + M X) := by
  obtain ⟨A,ha,n,J,hJ⟩ := hl
  obtain ⟨B,hb,m,K,hK⟩ := hm
  let I := Fin n ⊕ Fin m
  let u := (Fintype.equivFin I).symm
  let D := Sum.elim J K
  refine ⟨A+B,ha.add hb,_,D ∘ u,fun X => ?_⟩
  change L X + M X = _
  rw [hJ,hK,show (∑ i, dissipator ((D ∘ u) i) X) = ∑ i, dissipator (D i) X from
      u.sum_comp (fun j => dissipator (D j) X),Fintype.sum_sum_type]
  simp only [D,Sum.elim_inl,Sum.elim_inr,bracket,add_mul,mul_add,smul_sub,smul_add]
  abel

theorem stationary_add {L M : Op ι → Op ι} {H : Op ι} {β : ℝ}
    (hl : GibbsStationary β H L) (hm : GibbsStationary β H M) :
    GibbsStationary β H (fun X => L X + M X) := by
  intro X
  rw [mul_add, trace_add, hl X, hm X, zero_add]

def bath (r : ℝ → ℝ) (H : Alg e) (F : Tests e) (X : Alg e) :=
  ∑ x, ∑ j, ∑ w ∈ energyGaps H, r w • dissipator (component H w (letter F x j)) X

theorem scale_jump {r : ℝ} (hr : 0 ≤ r) (Y X : Op ι) :
    dissipator (Real.sqrt r • Y) X = r • dissipator Y X := by
  simp only [dissipator,conjTranspose_smul,star_trivial,smul_mul_assoc,mul_smul_comm,
    smul_add,smul_sub]
  simp only [smul_smul,← pow_two,Real.sq_sqrt hr]
  simp only [smul_comm r ((2:ℂ)⁻¹)]

theorem bath_markov (r : ℝ → ℝ) (hr : ∀ w, 0 ≤ r w) (H : Alg e) (F : Tests e) :
    Markov (bath r H F) := by
  let I := ((x : S) × Labels e x) × ↥(energyGaps H)
  let J (p : I) := Real.sqrt (r p.2) • component H p.2 (letter F p.1.1 p.1.2)
  let u := (Fintype.equivFin I).symm
  refine ⟨0,isHermitian_zero,_,J ∘ u,fun X => ?_⟩
  rw [show (∑ i, dissipator ((J ∘ u) i) X) = ∑ p, dissipator (J p) X from
      u.sum_comp (fun j => dissipator (J j) X)]
  simp only [bracket,zero_mul,mul_zero,sub_zero,smul_zero,zero_add,bath,I,Fintype.sum_prod_type,
    Fintype.sum_sigma,J,scale_jump (hr _)]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
  exact (Finset.sum_attach (energyGaps H)
    (fun w => r w • dissipator (component H w (letter F x j)) X)).symm

theorem component_gibbs {H : Op ι} (hh : H.IsHermitian) (β w : ℝ) (X : Op ι) :
    gibbs β H * component H w X = Real.exp (-β*w) • (component H w X * gibbs β H) := by
  have h := congrArg (fun Y => Y * ce H ((-β : ℝ) : ℂ)) (component_move hh w X ((-β : ℝ):ℂ))
  dsimp only [A.move] at h
  rw [mul_assoc,← ce_add,neg_add_cancel,ce_zero,mul_one,ce_real,neg_neg,smul_mul_assoc,
    ← Complex.ofReal_mul,← Complex.ofReal_exp,Complex.coe_smul] at h
  rw [gibbs,smul_mul_assoc,h,mul_smul_comm,smul_comm]

theorem balance_one {H Y : Op ι} (hh : H.IsHermitian) (hy : Y.IsHermitian)
    (β : ℝ) (r : ℝ → ℝ) (hr : ∀ w, r w = Real.exp (-β*w)*r (-w)) (X : Op ι) :
    (∑ w ∈ energyGaps H, trace (gibbs β H * (r w • dissipator (component H w Y) X))) = 0 := by
  let σ := gibbs β H
  let C := fun w => component H w Y
  let g := fun w => r w • trace (σ * (C w)ᴴ * C w * X)
  have flip (w : ℝ) : (C w)ᴴ = C (-w) := component_star hh hy w
  have eq (w : ℝ) : σ * C w = Real.exp (-β*w) • (C w * σ) := component_gibbs hh β w Y
  have comm (w : ℝ) : σ * (C w)ᴴ * C w = (C w)ᴴ * C w * σ := by
    rw [flip,eq,smul_mul_assoc,mul_assoc,eq,mul_smul_comm,smul_smul,← Real.exp_add,
      mul_neg,neg_add_cancel,Real.exp_zero,one_smul,mul_assoc]
  have gain (w : ℝ) :
      r w • trace (σ * ((C w)ᴴ * X * C w)) = g (-w) := by
    unfold g
    rw [← mul_assoc,trace_mul_comm _ (C w),flip (-w),neg_neg,flip w,hr w,
      mul_comm (Real.exp _),mul_smul,eq]
    simp only [smul_mul_assoc,trace_smul,mul_assoc]
  have loss (w : ℝ) : trace (σ * (X * ((C w)ᴴ * C w))) = trace (σ * (C w)ᴴ * C w * X) := by
    rw [← mul_assoc,trace_mul_comm,← mul_assoc,← comm]
  have step (w : ℝ) :
      trace (σ * (r w • dissipator (C w) X)) = g (-w) - g w := by
    rw [mul_smul_comm,trace_smul,dissipator,mul_sub,trace_sub,smul_sub,gain,
      mul_smul_comm,trace_smul,mul_add,trace_add,loss,← mul_assoc,← mul_assoc,
      ← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  have hs : (∑ w ∈ energyGaps H, g (-w)) = ∑ w ∈ energyGaps H, g w :=
    Finset.sum_bij' (fun w _ => -w) (fun w _ => -w)
      (fun _ hw => gap_neg hh hw) (fun _ hw => gap_neg hh hw)
      (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) (fun _ _ => rfl)
  change (∑ w ∈ energyGaps H, trace (σ * (r w • dissipator (C w) X))) = 0
  simp only [step,Finset.sum_sub_distrib,hs,sub_self]

theorem bath_stationary {H : Alg e} (hh : H.IsHermitian) (β : ℝ) (r : ℝ → ℝ)
    (hr : ∀ w, r w = Real.exp (-β*w)*r (-w)) (F : Tests e) :
    GibbsStationary β H (bath r H F) := by
  intro X
  simp only [bath,Matrix.mul_sum,trace_sum]
  exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun j _ =>
    balance_one hh (site_hermitian x _ (F.herm x j)) β r hr X

theorem davies_eq {κ : ℝ} (hk : 0 < κ) (β : ℝ) (H : Alg e) (F : Tests e) :
    davies κ β H F = bath (fun w => κ * daviesRate β w) H F := by
  have hr (w : ℝ) : 0 ≤ κ*daviesRate β w := by unfold daviesRate; positivity
  funext X
  simp only [davies,bath,scale_jump (hr _)]

end TwoD.D
