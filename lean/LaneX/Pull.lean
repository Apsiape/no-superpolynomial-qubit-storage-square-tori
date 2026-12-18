import LaneX.Merge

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


open TwoD.J (posSquare bracketB rotation)
set_option maxHeartbeats 500000
variable {a s t : Finset (Torus L)} {X Y U V : Alg e} {P : Alg (doubled e)}

theorem keep_amp {s : Finset S} {V : Alg d} (hv : Supported d s V) (X : Alg d) :
    keep d s (amp V X) = amp V (keep d s X) := by
  rw [amp,keep_right (sup_star hv),keep_left hv,amp]

theorem wire_amp (a : Finset (Torus L)) (V X : Alg e) :
    wire e a (amp V X) = amp (wire e a V) (wire e a X) := by
  rw [amp,map_mul,map_mul,wire_star,amp]

theorem compose_amp (U V X : Op ι) : amp (U*V) X = amp U (amp V X) := by
  simp only [amp,conjTranspose_mul,mul_assoc]

theorem amp_swap {U V : Op ι} (hc : Commute U V) (X : Op ι) :
    amp U (amp V X) = amp V (amp U X) := by rw [← compose_amp,hc.eq,compose_amp]

theorem support_amp {s : Finset S} {X Y : Alg d} (hx : Supported d s X)
    (hy : Supported d s Y) : Supported d s (amp X Y) :=
  sup_mul (sup_mul hx hy) (sup_star hx)

theorem amp_one (X : Op ι) : amp (1 : Op ι) X = X := by simp [amp]

theorem amp_rotation {U : Op ι} (hu : rotation U) (X : Op ι) :
    amp Uᴴ (amp U X) = X := by rw [← compose_amp,hu.2,amp_one]

theorem rev_adj (U : Op ι) : Uᴴᵀ = Uᵀᴴ := by ext; simp

theorem pull_A (hp : Cup e s P) (hu : Supported e s U)
    (hy : Supported e sᶜ Y) (a : Finset (Torus L)) (X : Alg e) :
    merge a P (amp U X) Y = amp Uᴴᵀ (merge a P X Y) := by
  have hc := commute_of (wire_layers hu Finset.univ) (wire_layers hy a)
    (disjoint_layers disjoint_compl_right)
  have hD := commute_of (wire_layers (sup_t hu) ∅) (wire_layers hy a)
    (disjoint_layers disjoint_compl_right)
  change Commute (hid e U) _ at hc
  change Commute (vis e Uᵀ) _ at hD
  apply wire_injective e ∅
  rw [wire_amp]
  change vis e _ = amp (vis e _) (vis e _)
  rw [show_merge,show_merge,packet,packet,amp,map_mul (hid e),map_mul (hid e),
    mul_assoc (hid e U * hid e X),mul_assoc (hid e U),keep_cycle (hid_sup U) (face_rear _)]
  rw [← mul_assoc (hid e Uᴴ),cup_flip hp (sup_star hu),← mul_assoc (hid e X),
    ← mul_assoc (hid e X),(vis_hid _ _).symm.eq]
  simp only [mul_assoc]
  rw [keep_left (vis_sup _),← hc.eq,← mul_assoc P,cup_return hp hu,mul_assoc P,hD.eq]
  rw [← mul_assoc P,← mul_assoc (hid e X),keep_right (vis_sup _),amp]
  simp only [vis,← wire_star,rev_adj,conjTranspose_conjTranspose,mul_assoc]

theorem pull_B (hp : Cup e s P) (hv : Supported e t V) (ht : Disjoint t a)
    (hs : s ⊆ a) (X Y : Alg e) :
    merge a P X (amp V Y) = amp V (merge a P X Y) := by
  have hc := commute_of hp.sites (wire_layers hv ∅) (disjoint_layers (ht.symm.mono_left hs))
  change Commute P (vis e V) at hc
  apply wire_injective e ∅
  rw [wire_amp]
  change vis e _ = amp (vis e _) (vis e _)
  rw [show_merge,show_merge,packet,packet,wire_amp,wire_vis hv ht,
    ← keep_amp (vis_sup V),amp,amp]
  simp only [← mul_assoc,← map_mul]
  rw [mul_assoc (hid e X) P,hc.eq,← mul_assoc,(vis_hid _ _).symm.eq]

theorem sep_amp {v w : Finset S} {U V X Y : Alg d} (hd : Disjoint v w)
    (hu : Supported d v U) (hv : Supported d w V) (hx : Supported d v X)
    (hy : Supported d w Y) :
    amp (U*V) (X*Y) = amp U X * amp V Y := by
  have hc := commute_of hv hx hd.symm
  have he := commute_of (sup_star hu) (support_amp hv hy) hd
  change amp (U*V) (X*Y) = U*X*Uᴴ*amp V Y
  rw [mul_assoc (U*X),he.eq]
  simp only [amp,conjTranspose_mul,mul_assoc]
  rw [← mul_assoc V,hc.eq,mul_assoc]

end TwoD.X
