import LaneJ.Motion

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


def lostBins (a : Axes S) (h r k : ℕ) (p : Front d) (t : ℝ) (s : ℕ) :=
  (p.sites t s).filter fun z => ¬rootBall a h r k z.2 z.1 s ⊆ nearPatch a r k

def nearErr (p : Front d) (t : ℝ) (X : Alg d) :=
  (p.near t)⁻¹*(X-p.project X)*p.near t

def putBack (F V X : Alg d) := F⁻¹*(V*X*Vᴴ)*F

def remaining (a : Axes S) (h r k : ℕ) (p : Front d) (F V : Alg d) : Drive d where
  radii := p.radii
  sites := lostBins a h r k p
  priceAt t s z := exp (28*s)*(2*‖p.letters t s z‖)
  letter t s z := putBack F V (nearErr p t (p.letters t s z))
  path t := putBack F V ((p.near t)⁻¹*((p.far t)⁻¹*p.retained t))

theorem front_total (hd : FrontData a h r k A B F T m p) (ht : t ∈ Icc (0:ℝ) 1) :
    pathH (remaining a h r k p F m.V) t =
      putBack F m.V (nearErr p t (transported p t)) := by
  rw [hd.total t ht]
  simp only [pathH,remaining,nearErr,putBack,map_sum,← Finset.sum_sub_distrib,
    Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro z hz hn
  have hh : rootBall a h r k z.2 z.1 s ⊆ nearPatch a r k := by
    by_contra h
    exact hn (Finset.mem_filter.mpr ⟨hz,h⟩)
  rw [hd.fixed _ (supported_mono hh (hd.direct _ ht s hs z hz).2.2.1)]
  simp

theorem direct_cost (hd : FrontData a h r k A B F T m p) (ht : t ∈ Icc (0:ℝ) 1)
    (hs : s ∈ p.radii t) {z : Address} (hz : z ∈ lostBins a h r k p t s) :
    exp (28*s)*(2*‖p.letters t s z‖) ≤ B*exp (-ask A*(s:ℝ)) := by
  have hc := (hd.direct _ ht s hs z (Finset.mem_filter.mp hz).1).2.2.2
  apply (mul_le_mul_of_nonneg_left hc (exp_pos _).le).trans_eq
  rw [mul_left_comm,← exp_add]
  congr 2
  ring

theorem short_escape (hi : 2*i < k)
    (hn : ¬rootBall a h r k i .direct s ⊆ nearPatch a r k) : k ≤ 4*s := by
  by_contra hh
  apply hn
  intro x hx
  obtain ⟨hu,h1,h2⟩ := Finset.mem_filter.mp hx
  simp only [radial,transverse,offset] at h1 h2
  exact Finset.mem_filter.mpr ⟨hu,by omega,by unfold offset; omega⟩

theorem direct_to_axis (hi : 2*i < k) (hk : k ≤ 4*s) :
    rootBall a h r k i .direct s ⊆ fourBalls a r (13*s) := by
  intro x hx
  obtain ⟨hu,h1,h2⟩ := Finset.mem_filter.mp hx
  simp only [radial,transverse,offset] at h1 h2
  exact Finset.mem_filter.mpr ⟨hu,by omega,by omega,by omega⟩

theorem near_to_axis (hk : k ≤ 4*s) :
    nearPatch a r k ⊆ fourBalls a r (13*s) := by
  intro x hx
  obtain ⟨hu,h1,h2⟩ := Finset.mem_filter.mp hx
  unfold offset at h2
  exact Finset.mem_filter.mpr ⟨hu,by omega,by omega,by omega⟩

theorem return_direct (hi : i ≤ 2*s) (hx : Expanded d (fourBalls a r) 14 X M) :
    Expanded d (rootBall a h r k i .direct) 14 X (exp (28*s)*M) := by
  apply expanded_linear (fun Z => Z) (by intros; rfl) (exp_pos _).le _ hx
  intro j Y hy
  have hs : fourBalls a r j ⊆ rootBall a h r k i .direct (2*s+j) := by
    intro x hz
    obtain ⟨hu,h1,h2,h3⟩ := Finset.mem_filter.mp hz
    simp only [rootBall,radial,transverse]
    exact Finset.mem_filter.mpr ⟨hu,by unfold offset; omega,by unfold offset; omega⟩
  apply Expanded.relax (.single _ (supported_mono hs hy))
  rw [← mul_assoc,← exp_add]
  push_cast; ring_nf; exact le_rfl

end TwoD.J
