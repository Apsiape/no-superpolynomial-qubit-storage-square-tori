import LaneX.Model

noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.X
open TwoD.B
open TwoD.J (Mesh Slots doubled drawn route layers original)

set_option linter.unusedSectionVars false

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {F : Interaction e}
variable {d₀ z m : ℕ} {r J β C c A B H Q q : ℝ} {t : PerRates}

set_option maxHeartbeats 480000


open TwoD.J (chart corner BandModel VisibleOp Dl Dr onSheet legZ rotation fillExit fourChoices BandForm)
set_option maxHeartbeats 870000
variable {Z Y : Finset (Torus L)} {A V X W D : Alg e} {K : Interaction e}
variable {i : Torus n} {f : TwoD.J.Frame e n} {b : Bool} {u k : ℕ}

theorem encode_bound (hd : Disjoint Z Y) (hx : Window C X 1) : Window C (encodeOp hd X) 1 := by
  have h := basis_window (split3 e hd) hx
  rw [inBasis_one] at h
  exact h

theorem encode_comm (hd : Disjoint Z Y) (hc : Commute X W) :
    Commute (encodeOp hd X) (encodeOp hd W) := by
  rw [Commute,SemiconjBy,← encode_mul,← encode_mul,hc.eq]

theorem verify_band (hd : Disjoint Z Y) (A : Alg e) (hr : RawBand g f i u k Z Y H K X W V) :
    BandForm (chart g f i) (corner g i) h u k H (model hd A V K X W) := by
  let m := model hd A V K X W
  let v := visible hd A V
  have hy : 0 < v.y := size_positive e Y
  letI : Nonempty (Fin v.y) := ⟨⟨0,hy⟩⟩
  have h₁ := model_left hd A V K hr.left.1 W
  have h₂ := model_right hd A V K X hr.right.1
  obtain ⟨c,hc⟩ := hr.left_pos
  obtain ⟨r,hr',hH⟩ := hr.right_pos
  have hl : (Dl m).PosDef := by rw [h₁]; exact window_pd (encode_bound hd hc)
  have hw : Window r (Dr m) 1 := by rw [h₂]; exact encode_bound hd hr'
  have ha : Commute (Dl m) (Dr m) := by rw [h₁,h₂]; exact encode_comm hd hr.apart
  have hs : Commute (Dl m) (fillExit v (Dr m)) := refill_comm m.entrance ha
  have ht := product_pd hl (window_pd hw) ha
  have he : v.split = amp (legZ v (boltz (1/2) m.K)) (Dl m * Dr m) := by
    have hx : encodeOp hd V =
        amp (((1 : Op (Label e (Z ∪ Y)ᶜ)) ⊗ₖ boltz (1/2) (middleOp Z (energy K))) ⊗ₖ
          (1 : Op (Label e Y))) (encodeOp hd X * encodeOp hd W) := by
      rw [hr.separated,encode_amp,encode_mul,middle_boltz hd hr.energy_on]
    rw [h₁,h₂]
    exact hx
  have hgood : (fillExit v (Dr m)).PosDef ∧
      ‖fillExit v (Dr m)‖ * ‖(fillExit v (Dr m))⁻¹‖ ≤ Real.exp (2*r) := refill_good hw
  refine ⟨⟨size_positive e _,size_positive e _,hy⟩,hr.sheet,hr.sectors,⟨?_,middle_read hr.energy_on⟩,
    ⟨hl,?_⟩,⟨window_pd hw,?_⟩,?_,hgood.2.trans (Real.exp_le_exp.mpr hH),he,?_⟩
  · exact (energy_hermitian K).submatrix _
  · rw [h₁]; exact model_confined hd A V K X W hr.left.2
  · rw [h₂]; exact model_confined hd A V K X W hr.right.2
  · intro U hu
    rcases hu with rfl|rfl|rfl|rfl
    · exact ht
    · exact product_pd hl hgood.1 hs
    · exact window_pd hw
    · exact hgood.1
  · rw [he]
    exact ht.posSemidef.mul_mul_conjTranspose_same _

end TwoD.X
