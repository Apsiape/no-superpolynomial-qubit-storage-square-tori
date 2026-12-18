import LaneJ.Residual
import LaneJ.CostD

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {S : Type} [Fintype S] [DecidableEq S] {a : Axes S} {d : Sites S}
variable {h r k i s j : ℕ} {e : Track} {w : Removal} {X Y : Alg d}
variable {A B C M N t : ℝ} {D : Drive d}
open Real
set_option maxHeartbeats 1700000
variable {T : Trial d} {m : Auxiliary d} {F G₀ P Z : Alg d}

open Set
variable {p : Front d} {Y₁ Y₂ : ℝ → Alg d}


theorem surrounding_norm (hd : FrontData a h r k A B F T m p) (ht : t ∈ Icc (0:ℝ) 1)
    (X : Alg d) : ‖nearErr p t X‖ ≤ 2*‖X‖ := by
  have hr := hd.near.unit t ht
  obtain ⟨_,h1,h2⟩ := unitary_norms hr
  rw [nearErr,rotation_inv hr]
  apply (norm_mul_le ..).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) h1).trans
  apply (norm_mul_le ..).trans
  apply (mul_le_of_le_one_left (norm_nonneg _) h2).trans
  linarith [norm_sub_le X (p.project X),hd.contractive X]

theorem surrounding_support (hd : FrontData a h r k A B F T m p) (ht : t ∈ Icc (0:ℝ) 1)
    (hk : k ≤ 4*s) (hi : 2*i < k) (hx : Supported d (rootBall a h r k i .direct s) X) :
    Supported d (fourBalls a r (13*s)) (nearErr p t X) := by
  have hu := supported_mono (near_to_axis (a := a) (r := r) hk) (projected_at hd ht)
  have hp := supported_mono (near_to_axis (a := a) (r := r) hk) (hd.onto X)
  have hc := supported_mono (direct_to_axis hi hk) hx
  exact sup_mul (sup_mul (sup_inverse hu (path_unit hd.near ht)) (sup_sub hc hp)) hu

theorem projected_support (ha : 0 ≤ A) (hd : FrontData a h r k A B F T m p) :
    Support a h r k A (remaining a h r k p F m.V) := by
  intro t ht s hs z hz
  obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hz
  obtain ⟨he,hi,h₁,_⟩ := hd.direct t ht s hs z hm
  rw [he] at hn h₁
  have hk := short_escape hi hn
  have hx := surrounding_support hd ht hk hi h₁
  have hh := hd.spread _ _ hx
  have hu := return_direct (s := s) (h := h) (k := k) (i := z.2) (by omega) hh
  simp only [remaining,putBack,he]
  apply hu.relax
  rw [mul_left_comm (exp (A*_))]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply mul_le_mul _ (surrounding_norm hd ht _) (norm_nonneg _) (exp_pos _).le
  rw [exp_le_exp]
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) s]

theorem missing_sites (hd : FrontData a h r k A B F T m p) (ht : t ∈ Icc (0:ℝ) 1)
    (hs : s ∈ p.radii t) {z : Address} (hz : z ∈ lostBins a h r k p t s) :
    dropped a h r k z.2 s z.1 .averageU := by
  obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hz
  have hu := hd.direct t ht s hs z hm
  exact ⟨hu.1,hu.2.1,hn⟩

end TwoD.J
