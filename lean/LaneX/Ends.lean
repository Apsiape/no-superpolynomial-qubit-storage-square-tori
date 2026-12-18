import LaneX.Turns
import LaneX.Focus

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


open TwoD.J (posSquare chart sideCollar Axes)
set_option maxHeartbeats 650000
variable {a s t u v w : Finset (Torus L)} {P Q : Alg (doubled e)}
variable {G K V W D X Y : Alg e}

structure Five (e : Sites (Torus L)) where
  ga : Alg e
  gb : Alg e
  ha : Alg e
  hb : Alg e
  clean : Alg e

def datum (a : Finset (Torus L)) (P : Alg (doubled e)) (F : Five e) :=
  pairedState a P F.ga F.gb F.ha F.hb F.clean

def times (F G : Five e) : Five e :=
  ⟨F.ga*G.ga,F.gb*G.gb,F.ha*G.ha,F.hb*G.hb,F.clean*G.clean⟩

structure LocalFive (v : Finset (Torus L)) (F : Five e) : Prop where
  ga : Supported e v F.ga
  gb : Supported e v F.gb
  ha : Supported e v F.ha
  hb : Supported e v F.hb
  clean : Supported e v F.clean

def frontA (F : Five e) := posSquare (F.ga * F.ha)
def frontB (F : Five e) := posSquare (F.hb * F.clean)

theorem datum_eq (a : Finset (Torus L)) (P : Alg (doubled e)) (F : Five e) :
    datum a P F = amp F.gb (merge a P (frontA F) (frontB F)) := by
  rw [datum,pairedState,eq_square,eq_square]; rfl

theorem squares_apart (hd : Disjoint v w) (hx : Supported e v X) (hy : Supported e w Y) :
    posSquare (X*Y) = posSquare X * posSquare Y := by
  have hc := commute_of (square_on hy) (sup_star hx) hd.symm
  rw [square_mul,amp,mul_assoc,hc.eq,← mul_assoc]
  rfl

theorem times_split {F G : Five e} (hf : LocalFive v F) (hg : LocalFive w G) (hd : Disjoint v w) :
    frontA (times F G) = frontA F * frontA G ∧ frontB (times F G) = frontB F * frontB G := by
  simp only [frontA,frontB,times]
  have aux {U V X Y : Alg e} (hu : Supported e v U) (hv : Supported e w V)
      (hx : Supported e v X) (hy : Supported e w Y) :
      posSquare (U*V*(X*Y)) = posSquare (U*X) * posSquare (V*Y) := by
    rw [mul_assoc,← mul_assoc V,(commute_of hv hx hd.symm).eq,mul_assoc X,← mul_assoc,
      squares_apart hd (sup_mul hu hx) (sup_mul hv hy)]
  exact ⟨aux hf.ga hg.ga hf.ha hg.ha,aux hf.hb hg.hb hf.clean hg.clean⟩

theorem front_on {F : Five e} (hf : LocalFive v F) :
    Supported e v (frontA F) ∧ Supported e v (frontB F) :=
  ⟨square_on (sup_mul hf.ga hf.ha),square_on (sup_mul hf.hb hf.clean)⟩

theorem datum_on {F : Five e} (hf : LocalFive v F) (hp : Cup e s P) (hs : s ⊆ v)
    (a : Finset (Torus L)) : Supported e v (datum a P F) := by
  rw [datum_eq]
  exact support_amp hf.gb (merge_onto (packet_local hp hs (front_on hf).1 (front_on hf).2 a))

theorem datum_times {F G : Five e} (hf : LocalFive v F) (hg : LocalFive w G)
    (hp : Cup e s P) (hq : Cup e t Q) (hs : s ⊆ v) (ht : t ⊆ w)
    (hd : Disjoint v w) (a : Finset (Torus L)) :
    datum a (P*Q) (times F G) = datum a P F * datum a Q G := by
  rw [datum_eq,datum_eq,datum_eq,(times_split hf hg hd).1,(times_split hf hg hd).2,
    merge_disjoint hp hq hs ht (front_on hf).1 (front_on hf).2 (front_on hg).1 (front_on hg).2 hd]
  exact sep_amp hd hf.gb hg.gb
    (merge_onto (packet_local hp hs (front_on hf).1 (front_on hf).2 a))
    (merge_onto (packet_local hq ht (front_on hg).1 (front_on hg).2 a))

theorem datum_extra {F : Five e} (hf : LocalFive v F) (hp : Cup e s P) (hq : Cup e t Q)
    (hs : s ⊆ v) (ht : t ⊆ w) (hd : Disjoint v w) (a : Finset (Torus L)) :
    datum a (P*Q) F = datum a P F := by
  have he := merge_disjoint hp hq hs ht (front_on hf).1 (front_on hf).2
    (sup_one e w) (sup_one e w) hd a
  rw [merge_identity a hq,mul_one,mul_one,mul_one] at he
  rw [datum_eq,datum_eq,he]

theorem pair_split {F G : Five e} (hf : LocalFive v F) (hg : LocalFive w G)
    (hp : Cup e s P) (hq : Cup e t Q) (hs : s ⊆ v) (ht : t ⊆ w)
    (hd : Disjoint v w) (a : Finset (Torus L)) :
    Supported e v (datum a (P*Q) F) ∧ Supported e w (datum a (P*Q) G) ∧
    datum a (P*Q) (times F G) = datum a (P*Q) G * datum a (P*Q) F := by
  have hc := commute_of hp.sites hq.sites (disjoint_layers (hd.mono hs ht))
  have h₁ := datum_on hf hp hs a
  have h₂ := datum_on hg hq ht a
  have he : datum a (P*Q) G = datum a Q G := by
    rw [hc.eq,datum_extra hg hq hp ht hs hd.symm a]
  rw [he,datum_extra hf hp hq hs ht hd a,datum_times hf hg hp hq hs ht hd a]
  exact ⟨h₁,h₂,(commute_of h₁ h₂ hd).eq⟩

theorem pair_lift {F : Five e} (hp : Cup e s P) (hs : s ⊆ a) (ht : Disjoint t a)
    (hx : Supported e s X) (hy : Supported e t Y) (hu : Xᴴ = X)
    (hw : Supported e sᶜ (frontB F)) (hk : Supported e sᶜ F.gb) :
    pairedState a P (X*F.ga) (Y*F.gb) F.ha F.hb F.clean =
      amp (Xᵀ*Y) (datum a P F) := by
  have hc := commute_of (sup_t hx) hk disjoint_compl_right
  have hd := commute_of (sup_t hx) hy (ht.symm.mono_left hs)
  unfold frontB at hw
  rw [datum_eq,pairedState,eq_square F.hb,compose_amp,compose_amp,eq_square F.ga,
    pull_A hp hx hw,hu,compose_amp Xᵀ,amp_swap hd,amp_swap hc]
  rfl

end TwoD.X
