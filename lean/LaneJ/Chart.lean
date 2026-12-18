import LaneJ.Distance
import LaneJ.Contact

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {L n h k r : ℕ} {g : Mesh L n h} {d : Sites (Torus L)} {i : Torus n}
    {f : Frame d n} {b : Bool} {G₀ F P : Alg d} {A B H δ : ℝ}
    {T : Trial d} {m : Auxiliary d}
open Real
set_option maxHeartbeats 1800000

variable {x y : Torus L} {s j : ℕ} {e : Track}

theorem axes_lipschitz (g : Mesh L n h) (f : Frame d n) (i : Torus n) (x y : Torus L) :
    let a := chart g f i
    offset (a.R y) (a.R x) ≤ torusDist x y ∧
    offset (a.d y) (a.d x) ≤ torusDist x y := by
  have hu := torus_triangle (corner g i) x y
  have hv := torus_triangle (corner g i) y x
  have he := torus_symm x y
  dsimp only [chart,offset]
  constructor
  · omega
  have h₁ := cycle_triangle (corner g i).1 x.1 y.1
  have h₂ := cycle_triangle (corner g i).2 x.2 y.2
  have h₃ := cycle_triangle (corner g i).1 y.1 x.1
  have h₄ := cycle_triangle (corner g i).2 y.2 x.2
  unfold torusDist at he ⊢
  omega

theorem site_envelope (g : Mesh L n h) (f : Frame d n) (i : Torus n) (x : Torus L) (s : ℕ) :
    atSite (chart g f i) x s ⊆ around (chart g f i) x s := by
  intro y hy
  obtain ⟨hm,hs⟩ := Finset.mem_filter.mp hy
  obtain ⟨hr,hd⟩ := axes_lipschitz g f i x y
  exact Finset.mem_filter.mpr ⟨hm,hr.trans hs,hd.trans hs⟩

theorem place_original {l : ℕ} (hx : x ∈ rootBall (chart g f i) h r k j e l) :
    atSite (chart g f i) x s ⊆ rootBall (chart g f i) h r k j e (l+s) := by
  intro y hy
  obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp hx
  obtain ⟨hm,h₃,h₄⟩ := Finset.mem_filter.mp (site_envelope _ _ _ _ _ hy)
  unfold offset at h₁ h₂ h₃ h₄
  exact Finset.mem_filter.mpr ⟨hm,by unfold offset; omega,by unfold offset; omega⟩

theorem single_ball_adapter (hs : ∀ x ∈ probes (chart g f i) r k, ∀ j : ℕ, ∀ X : Alg d,
    Supported d (atSite (chart g f i) x j) X →
    Expanded d (atSite (chart g f i) x) 64 (F⁻¹*X*F) (exp (A*((j:ℝ)+1))*‖X‖)) :
    CollarSupport (chart g f i) r k F A := by
  intro x hx j X hX
  have he := hs x hx j X hX
  generalize (F⁻¹*X*F) = Y, (exp (A*((j:ℝ)+1))*‖X‖) = M at he ⊢
  induction he with
  | single l hl => exact .single l (supported_mono (site_envelope _ _ _ _ _) hl)
  | add _ _ h₁ h₂ => exact .add h₁ h₂
  | relax _ hc ih => exact .relax ih hc

end TwoD.J
