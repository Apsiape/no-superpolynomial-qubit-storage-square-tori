import LaneD.PanelWeights
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

theorem amplitude_state {X : Op ι} (hx : hs X = 1) : IsState (X*Xᴴ) := by
  have h := hs_sq X
  rw [hx,one_pow,hsSq] at h
  refine ⟨posSemidef_self_mul_conjTranspose _,?_⟩
  rw [trace_mul_comm]
  have he := congrArg Matrix.trace (posSemidef_conjTranspose_mul_self X).isHermitian.eq
  rw [trace_conjTranspose] at he
  exact Complex.ext h.symm (by simpa using Complex.conj_eq_iff_im.mp he)

theorem amplitude_close {X Y : Op ι} {δ : ℝ} (hx : hs X = 1) (hy : hs Y = 1)
    (h : hs (X-Y) ≤ δ) : Within (2*δ) (X*Xᴴ) (Y*Yᴴ) := by
  have hd := (amplitude_state hx).1.isHermitian.sub (amplitude_state hy).1.isHermitian
  exact (within_iff hd).mpr ((density_distance hx hy hd).trans (by gcongr))

theorem undo_close {X Y U : Op ι} {δ : ℝ} (hu : U ∈ unitary _)
    (hx : hs X = 1) (hy : hs Y = 1) (h : hs (X-Y) ≤ δ) :
    Within (2*δ) (conjugateC Uᴴ (X*Xᴴ)) ((Uᴴ*Y)*(Uᴴ*Y)ᴴ) := by
  have he (W : Op ι) : hs (Uᴴ*W) = hs W := hs_unitary_left ⟨_,unitary_star hu⟩ _
  have hp : hs (Uᴴ*X - Uᴴ*Y) ≤ δ := by rw [← mul_sub,he];exact h
  rw [conjugateC_eval,← mul_assoc,mul_assoc (Uᴴ*X),← conjTranspose_mul]
  exact amplitude_close ((he _).trans hx) ((he _).trans hy) hp

variable {I : Type} {f : I → Panel d} {l : List I}

theorem strip_gram (w : ∀ i, PanelParts (f i)) {X : Op (Config d × κ)}
    (hd : l.Pairwise (fun i j => Disjoint (f i).region (f j).region))
    (hx : ∀ i ∈ l, Intertwines (f i) X) :
    let U := liftR κ (rotations w l)
    let Z := stripPanels f l X
    (Uᴴ * X) * (Uᴴ * X)ᴴ = Z * liftR κ (weights w l) * Zᴴ := by
  intro U Z
  have hu : U ∈ unitary _ := lift_unitary (rotations_unit w _)
  have he : Uᴴ * X = Z * liftR κ (layerProduct w l) := by
    have h := dress_eq w hd (strip_all hd hx)
    rw [restore_all] at h
    change X = U * Z * liftR κ (layerProduct w l) at h
    conv_lhs => rw [h]
    rw [← mul_assoc,← mul_assoc,show Uᴴ * U = 1 from hu.1,one_mul]
  rw [he,conjTranspose_mul,← lift_adj,mul_assoc,← mul_assoc (liftR κ _),← lift_mul,
    layer_square w hd,mul_assoc]

theorem common_weight [Fintype I] (w : ∀ i, PanelParts (f i)) {X : Op (Config d × κ)}
    (hd : ∀ i j, i ≠ j → Disjoint (f i).region (f j).region)
    (hl : l.Nodup) (hl' : ∀ i, i ∈ l)
    {δ : I → ℝ} (hx : hs X = 1) (hδ : ∑ i, δ i < 1)
    (h : ∀ i, ∃ Y, Intertwines (κ := κ) (f i) Y ∧ hs (X-Y) ≤ δ i) :
    let U := liftR κ (rotations w l)
    ∃ Z : Op (Config d × κ), (∀ i, Outside (d := d) (f i).patch Z) ∧
      IsState (Z * liftR κ (weights w l) * Zᴴ) ∧
      Within (4 * ∑ i, δ i) (conjugateC Uᴴ (X*Xᴴ)) (Z * liftR κ (weights w l) * Zᴴ) := by
  intro U
  obtain ⟨Y,hy,hp,he⟩ := simultaneous_panels hd hx hδ h
  have hh : l.Pairwise (fun i j => Disjoint (f i).region (f j).region) :=
    List.Pairwise.imp (fun {i j} h => hd i j h) hl
  have hu : U ∈ unitary _ := lift_unitary (rotations_unit w _)
  have hy' : hs (Uᴴ*Y) = 1 :=
    (hs_unitary_left (⟨_,unitary_star hu⟩ : Matrix.unitaryGroup _ ℂ) Y).trans hy
  refine ⟨stripPanels f l Y,fun i => strip_all hh (fun j _ => hp j) i (hl' i),?_⟩
  have hg := strip_gram w hh (fun j _ => hp j)
  dsimp only at hg
  rw [← hg]
  exact ⟨amplitude_state hy',within_mono (undo_close hu hx hy he) (by linarith)⟩

end TwoD.D
