import LaneB.BandGroup
import LaneB.RowProject
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}

variable {Z : Finset (Torus L)} {v : TwoD.J.Visible}

theorem band_box {H : ℝ} {a : Axes (Torus L)} {m : BandModel e Z v}
    (h : unitTests g a H m) {D : VisibleOp v} (hd : fourChoices m D) {x : Torus L} {j : ℕ}
    {s : Finset (Torus L)} (hs : s ⊆ Z) {b : Bool} (ht : s ⊆ atSite a x j ∩ tape g b)
    (U : Alg e) (hu : U ∈ unitary (Alg e)) (hx : Supported e s U) :
    orderBox D (Real.exp (H*((j:ℝ)+1))) (amp (bandLift m U) D) := by
  have hh := h D hd x j b (bandRead m U) (read_unit m (supported_mono hs hx) hu)
    (by rw [sheet_read m (supported_mono hs hx)]; exact supported_mono ht hx)
  have hl := psd_iff.mp hh.1
  have hl' := smul_le_smul_of_nonneg_left hl (Real.exp_pos (H*((j:ℝ)+1))).le
  rw [smul_smul,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero,one_smul] at hl'
  exact ⟨hl',psd_iff.mp hh.2⟩

theorem leg_bound {v : TwoD.J.Visible} (T : Op (Fin v.z)) : ‖legZ v T‖ ≤ ‖T‖ :=
  (lift_norm (κ := Fin v.y) (external (Fin v.j) T)).trans (external_norm _)

theorem band_leg_adj (v : TwoD.J.Visible) (T : Op (Fin v.z)) : (legZ v T)ᴴ = legZ v Tᴴ := by
  simp only [legZ,conjTranspose_kronecker,conjTranspose_one]

theorem bands {i : Torus n} {b : Bool} {r k : ℕ} {H : ℝ} (hh : 1 ≤ H) :
    TwoD.J.Bands g f i b r k H := by
  intro v m hf hu D hd x j T ht
  let a := chart g f i
  let Z := bandSites g f i b r k
  let u := atSite a x j ∩ Z
  let s := u ∩ tape g false
  let t := u \ tape g false
  have hs : s ⊆ Z := fun _ hx => (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).2
  have ht' : t ⊆ Z := fun _ hx => (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx).1).2
  have hs1 : s ⊆ atSite a x j ∩ tape g false := by
    intro p hp
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hp
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h1).1,h2⟩
  have ht1 : t ⊆ atSite a x j ∩ tape g true := by
    intro p hp
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hx,hz⟩ := Finset.mem_inter.mp h1
    refine Finset.mem_inter.mpr ⟨hx,?_⟩
    cases b <;> simp [Z,bandSites,h2] at hz <;> tauto
  have hst : Disjoint s t := Finset.disjoint_left.mpr (fun _ h h' =>
    (Finset.mem_sdiff.mp h').2 (Finset.mem_inter.mp h).2)
  have he : s ∪ t = u := by ext; simp [s,t]; tauto
  obtain ⟨Y,hY,hc⟩ := pair_center m hs ht' hst (Real.exp_pos _).le
    (band_box hu hd hs hs1) (band_box hu hd ht' ht1)
  have hT : Supported e (s ∪ t) (TwoD.J.onSheet m T) := by
    have hz : Supported e Z (TwoD.J.onSheet m T) := ⟨_,rfl⟩
    rw [he]
    have h0 := keep_support u (TwoD.J.onSheet m T)
    unfold u at h0
    rw [← keep_inter,keep_fixed hz,keep_fixed ht] at h0
    exact h0
  have hh' (X) (hx : Supported e (s ∪ t) (TwoD.J.onSheet m X)) :
      Commute (legZ v X) Y := by
    have h' := hc _ hx
    change Commute (legZ v (bandRead m (TwoD.J.onSheet m X))) Y at h'
    rwa [read_sheet] at h'
  have hA : Supported e (s ∪ t) (TwoD.J.onSheet m Tᴴ) := by
    have hg : TwoD.J.onSheet m Tᴴ = (TwoD.J.onSheet m T)ᴴ := by
      rw [TwoD.J.onSheet,TwoD.J.onSheet,embed_adj]
      rfl
    rw [hg]
    exact supported_adjoint hT
  have h0 := (hf.faithful D hd).posSemidef.nonneg
  apply psd_iff.mpr
  apply (box_amp (by positivity) h0 hY (hh' T hT) (by rw [band_leg_adj]; exact hh' Tᴴ hA)).trans
  apply smul_le_smul_of_nonneg_right _ h0
  apply pow_le_pow_left₀ (by positivity)
  rw [← Real.exp_add]
  apply mul_le_mul _ (leg_bound T) (norm_nonneg _) (Real.exp_pos _).le
  rw [Real.exp_le_exp]
  have h1 : 0 ≤ H*((j:ℝ)+1) := mul_nonneg (by linarith) (by positivity)
  linarith


end TwoD.B
