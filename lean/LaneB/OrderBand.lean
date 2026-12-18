import LaneB.Insertion
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {τ υ : Type} [Fintype τ] [DecidableEq τ] [Fintype υ] [DecidableEq υ]

def OrderBand (l u : ℝ) (A B : Op ι) := l • B ≤ A ∧ A ≤ u • B

theorem band_close {a : ℝ} {A B : Op ι} : OrderBand (1-a) (1+a) A B ↔ Close a A B := by
  simp only [OrderBand,Close,psd_iff]

theorem band_chain {l u r s : ℝ} {A B D : Op ι} (hl : 0 ≤ l) (hu : 0 ≤ u)
    (h : OrderBand l u A B) (k : OrderBand r s B D) : OrderBand (l*r) (u*s) A D := by
  unfold OrderBand
  rw [← smul_smul,← smul_smul]
  exact ⟨(smul_le_smul_of_nonneg_left k.1 hl).trans h.1,
    h.2.trans (smul_le_smul_of_nonneg_left k.2 hu)⟩

theorem band_map {l u : ℝ} {A B : Op ι} (f : Op ι → Op κ) (hm : Monotone f)
    (hs : ∀ x X, f ((x:ℝ) • X) = x • f X) (h : OrderBand l u A B) :
    OrderBand l u (f A) (f B) := by
  rw [OrderBand,← hs,← hs]
  exact ⟨hm h.1,hm h.2⟩

theorem band_amp {l u : ℝ} {A B : Op ι} (G : Op ι) (h : OrderBand l u A B) :
    OrderBand l u (amp G A) (amp G B) :=
  band_map _ (fun _ _ ht => amp_mono G ht) (fun r X => by
    simp only [amp,Matrix.mul_smul,Matrix.smul_mul]) h

theorem band_link {l u r s : ℝ} {A A' : Op (υ × τ)} {B B' : Op (υ × κ)}
    (hl : 0 ≤ l) (hu : 0 ≤ u) (ha' : 0 ≤ A') (hb : 0 ≤ B)
    (h : OrderBand l u A A') (k : OrderBand r s B B') :
    OrderBand (l*r) (u*s) (link A B) (link A' B') := by
  apply band_chain hl hu (B := link A' B)
  · exact band_map (fun X => link X B) (fun _ _ ht => link_mono_left ht hb)
      (fun _ _ => link_scale_left _ _ _) h
  · exact band_map (link A') (fun _ _ ht => link_mono_right ha' ht)
      (fun _ _ => link_scale_right _ _ _) k

theorem link_spread {l u r s : ℝ} {A : Op (υ × τ)} {B : Op (υ × κ)}
    (hl : 0 ≤ l) (hu : 0 ≤ u) (hb : 0 ≤ B) (h : OrderBand l u A 1)
    (k : OrderBand r s B 1) :
    OrderBand (l*r*Fintype.card υ) (u*s*Fintype.card υ) (link A B) 1 := by
  have he := band_link hl hu zero_le_one hb h k
  rwa [link_identity,OrderBand,smul_smul,smul_smul] at he

theorem band_flip {l u : ℝ} {A B : Op ι} (hl : 0 < l) (hu : 0 < u)
    (h : OrderBand l u A B) : OrderBand u⁻¹ l⁻¹ B A := by
  constructor
  · simpa only [smul_smul,inv_mul_cancel₀ hu.ne',one_smul] using smul_le_smul_of_nonneg_left h.2 (inv_pos.mpr hu).le
  · simpa only [smul_smul,inv_mul_cancel₀ hl.ne',one_smul] using smul_le_smul_of_nonneg_left h.1 (inv_pos.mpr hl).le

theorem band_transfer {l u a b : ℝ} {A B : Op ι} (hl : 0 < l) (hu : 0 < u)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (f : Op ι → Op ι) (hm : Monotone f)
    (hs : ∀ x X, f ((x:ℝ) • X) = x • f X) (h : OrderBand l u A B) (k : OrderBand a b (f B) B) :
    OrderBand (l*(a*u⁻¹)) (u*(b*l⁻¹)) (f A) A :=
  band_chain hl.le hu.le (band_map f hm hs h) (band_chain ha hb k (band_flip hl hu h))


end TwoD.B
