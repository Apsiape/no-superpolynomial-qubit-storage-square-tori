import LaneX.Bell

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

variable {a s t w : Finset (Torus L)} {X Y X' Y' : Alg e} {P Q : Alg (doubled e)}
variable {l u l' u' : ℝ}

def packet (a : Finset (Torus L)) (P : Alg (doubled e)) (X Y : Alg e) :=
  hid e X * (P * wire e a Y)

def merge (a : Finset (Torus L)) (P : Alg (doubled e)) (X Y : Alg e) :=
  uncover e ∅ (packet a P X Y)

theorem show_merge (a : Finset (Torus L)) (P : Alg (doubled e)) (X Y : Alg e) :
    vis e (merge a P X Y) = keep (doubled e) (face L) (packet a P X Y) :=
  wire_uncover .. 

theorem merge_identity (a : Finset (Torus L)) (hp : Cup e s P) :
    merge a P 1 1 = 1 := by
  apply wire_injective e ∅
  change vis e _ = vis e _
  rw [show_merge,packet,map_one,map_one,map_one,mul_one,one_mul,hp.flat]

theorem packet_pos (hp : Cup e s P) (hy : Supported e sᶜ Y) (a : Finset (Torus L)) (hy' : 0 ≤ Y) :
    0 ≤ P * wire e a Y :=
  sep_mul (disjoint_layers disjoint_compl_right) hp.sites (wire_layers hy a) hp.pos (wire_pos _ hy')

theorem merge_pos (hp : Cup e s P) (hy : Supported e sᶜ Y) (a : Finset (Torus L))
    (hx' : 0 ≤ X) (hy' : 0 ≤ Y) : 0 ≤ merge a P X Y := by
  rw [← wire_le ∅,map_zero]
  change 0 ≤ vis e _
  rw [show_merge]
  exact keep_positive_product (hid_sup _) (face_rear _) (wire_pos _ hx') (packet_pos hp hy a hy')

theorem merge_left (hp : Cup e s P) (hy : Supported e sᶜ Y) (a : Finset (Torus L))
    (hy' : 0 ≤ Y) (hx : X ≤ X') : merge a P X Y ≤ merge a P X' Y := by
  rw [← sub_nonneg]
  convert! merge_pos hp hy a (sub_nonneg.mpr hx) hy' using 1
  apply wire_injective e ∅
  change vis e _ = vis e _
  rw [map_sub,show_merge,show_merge,show_merge,packet,packet,packet,map_sub,sub_mul,map_sub]

theorem merge_right (hp : Cup e s P) (hy : Supported e sᶜ Y) (hy' : Supported e sᶜ Y')
    (a : Finset (Torus L)) (hx : 0 ≤ X) (h : Y ≤ Y') :
    merge a P X Y ≤ merge a P X Y' := by
  rw [← sub_nonneg]
  convert! merge_pos hp (sup_sub hy' hy) a hx (sub_nonneg.mpr h) using 1
  apply wire_injective e ∅
  change vis e _ = vis e _
  rw [map_sub,show_merge,show_merge,show_merge,packet,packet,packet,map_sub,mul_sub,mul_sub,map_sub]

theorem merge_scale (a : Finset (Torus L)) (P : Alg (doubled e)) (X Y : Alg e) (r : ℝ) :
    merge a P (r • X) Y = r • merge a P X Y ∧ merge a P X (r • Y) = r • merge a P X Y := by
  constructor <;> apply wire_injective e ∅ <;>
    rw [wire_scale] <;> change vis e _ = r • vis e _ <;>
    rw [show_merge,show_merge] <;>
    simp only [packet,hid,wire_scale,smul_mul_assoc,mul_smul_comm,map_smul]

theorem merge_order (hp : Cup e s P) (hy : Supported e sᶜ Y) (hy' : Supported e sᶜ Y')
    (a : Finset (Torus L)) (hl : 0 ≤ l) (hu : 0 ≤ u) (hx' : 0 ≤ X') (hY : 0 ≤ Y)
    (h₁ : OrderBand l u X X') (h₂ : OrderBand l' u' Y Y') :
    OrderBand (l*l') (u*u') (merge a P X Y) (merge a P X' Y') := by
  apply band_chain hl hu (B := merge a P X' Y)
  · unfold OrderBand
    rw [← (merge_scale _ _ _ _ _).1,← (merge_scale _ _ _ _ _).1]
    exact ⟨merge_left hp hy a hY h₁.1,merge_left hp hy a hY h₁.2⟩
  · unfold OrderBand
    rw [← (merge_scale _ _ _ _ _).2,← (merge_scale _ _ _ _ _).2]
    exact ⟨merge_right hp (sup_smul _ hy') hy a hx' h₂.1,
      merge_right hp hy (sup_smul _ hy') a hx' h₂.2⟩

theorem merge_onto {v : Finset (Torus L)} (hs : Supported (doubled e) (layers v) (packet a P X Y)) :
    Supported e v (merge a P X Y) := by
  apply wire_local ∅
  change Supported _ _ (vis e _)
  rw [show_merge]
  apply supported_mono _ (keep_both (keep_support _ _) (keep_restrict _ hs))
  intro p hp
  obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hp
  exact (port_mem _).mpr ⟨(Finset.mem_filter.mp h₂).2,((port_mem _).mp h₁).2⟩

theorem packet_local {v : Finset (Torus L)} (hp : Cup e s P)
    (hs : s ⊆ v) (hx : Supported e v X) (hy : Supported e v Y) (a : Finset (Torus L)) :
    Supported (doubled e) (layers v) (packet a P X Y) := by
  have h₁ : layers s ⊆ layers v := fun p h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs
    (Finset.mem_filter.mp h).2⟩
  exact sup_mul (wire_layers hx _) (sup_mul (supported_mono h₁ hp.sites) (wire_layers hy _))

theorem merge_disjoint (hp : Cup e s P) (hq : Cup e t Q)
    {v w : Finset (Torus L)} (hs : s ⊆ v) (ht : t ⊆ w)
    (hx : Supported e v X) (hy : Supported e v Y)
    (hx' : Supported e w X') (hy' : Supported e w Y') (hd : Disjoint v w)
    (a : Finset (Torus L)) :
    merge a (P*Q) (X*X') (Y*Y') = merge a P X Y * merge a Q X' Y' := by
  have h₁ := packet_local hp hs hx hy a
  have h₂ := packet_local hq ht hx' hy' a
  have h₃ : Supported (doubled e) (layers v) P :=
    supported_mono (fun _ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs
      (Finset.mem_filter.mp h).2⟩) hp.sites
  have h₄ : Supported (doubled e) (layers w) Q :=
    supported_mono (fun _ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht
      (Finset.mem_filter.mp h).2⟩) hq.sites
  apply wire_injective e ∅
  change vis e _ = vis e _
  rw [map_mul,show_merge,show_merge,show_merge,← keep_product _ (disjoint_layers hd) h₁ h₂]
  congr 1
  have he := commute_of (sup_mul h₃ (wire_layers hy a))
    (wire_layers hx' Finset.univ) (disjoint_layers hd)
  have hf := commute_of (wire_layers hy a) h₄ (disjoint_layers hd)
  simp only [packet,hid,map_mul,mul_assoc]
  rw [← mul_assoc Q,← hf.eq,mul_assoc (wire e a Y),← mul_assoc P,← mul_assoc _ (P * wire e a Y),← he.eq]
  simp only [mul_assoc]

end TwoD.X
