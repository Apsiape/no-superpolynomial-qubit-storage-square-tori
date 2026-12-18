import LaneB.FrameProduct
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}

variable {W : Alg e} {C ε η : ℝ} {s : Finset (Torus L)}

variable {U : Matrix.unitaryGroup (Config e) ℂ} {K H P D : Alg e}
    {R : Torus n → Alg e} {J : Torus n → Finset (Torus L)}

theorem exterior (hd : ∀ i j, i ≠ j → Disjoint (vertex g i ∪ J i) (vertex g j ∪ J j))
    (hj : ∀ i, J i ⊆ (interiors g)ᶜ) (hs : ∀ i, Supported e (vertex g i ∪ J i) (R i))
    (hk : Supported e (interiors g)ᶜ K) (hr : H*D = (Finset.univ.toList.map R).prod)
    (hm : 0 < mass (zGram (K*H*D))) (hu : IsUnit D)
    (hp : zGram (rotate U W) = zGram (K*H*P)) (hw : TwoD.hs W = 1)
    (hc : 16 ≤ C) : TwoD.J.Exterior g W (cutFrame U K H P D R J) C := by
  have hn : mass (zGram (K*H*P)) = 1 := by
    rw [← hp,zGram,mass_amp,← hs_sq,rotate_hs,hw,one_pow]
  have hb := posSemidef_self_mul_conjTranspose (K*H*D)
  refine ⟨hd,hj,fun i => block_mul_support (hs i) (supported_adjoint (hs i)),
    fun i => posSemidef_self_mul_conjTranspose (R i),supported_scale hk _,
    frame_product hd hs hr hm,hb.smul (inv_pos.mpr hm).le,?_,?_⟩
  · dsimp only [cutFrame]
    rw [mass_smul,inv_mul_cancel₀ hm.ne']
  intro ε he ht
  have hε : 0 ≤ ε := (norm_nonneg _).trans he
  have hl := rel_congruence (A := P) (x := ε) hu he (by linarith) (K*H)
  have ho := frame_close hε ht hn hb.nonneg hm hl
  change TraceTests _ (zGram (rotate U W)) _
  rw [hp]
  intro T hT
  exact (frame_test hn ho T hT).trans (by gcongr)


end TwoD.B
