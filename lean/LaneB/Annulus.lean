import LaneB.IslandCoordinates
import LaneB.IslandShift
import LaneB.NamedSweep
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}

variable {d₀ z m : ℕ} {r J β C c : ℝ} {H : Interaction e}

def annulusDrift (b c : ℝ) := Real.sqrt ((1+c)*(1+b)*(1+c)-1)

def islandScale (C c N : ℝ) (h : ℕ) := C/4 * N * Real.exp (-c*h)

def islandGrad (C N : ℝ) (h : ℕ) := C*N*Real.exp (C*h)

structure Annulus (s : Finset (Torus L)) (W : Alg e) (h : ℕ) (B C c : ℝ) where
  split : Config e ≃ (ι × κ)
  op : Op (ι × κ)
  state : Op (ι × κ)
  pos : 0 ≤ state
  unitary : Matrix.unitaryGroup (Config e) ℂ
  approx : Matrix.unitaryGroup (Config e) ℂ
  a : ℝ
  b : ℝ
  d : ℝ
  δ : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  hd : 0 ≤ d
  gram : Close a (trOut (opᴴ*op)) 1
  restored : Close b (amp op (liftR κ (trOut state))) state
  upper : zGram (rotate unitary W) ≤ (1+d) • inBasis split state
  lower : inBasis split state ≤ (1+d) • zGram (rotate unitary W)
  rotateError : ‖(unitary : Alg e) - (approx : Alg e)‖ ≤ δ
  place : ∀ i, Supported e (ballOn s (5*h))
    (rotate (star approx) (inFamily split (reduced a op) i))
  outside : ∀ X : Op ι, Supported e (ballOn s h)ᶜ
    (rotate (star approx) (inBasis split (liftR κ X)))
  origin : Torus L
  size : ℕ
  fits : size ≤ L
  covers : ballOn s (5*h) ⊆ sq origin size
  extent : 2*(B*volume L*Real.exp (B*(size+1))) ≤ islandGrad C (volume L) h
  price : 2*a+(2*annulusDrift b d+8*δ) ≤ islandScale C c (volume L) h

theorem annulus_gap {s t : Finset (Torus L)} (hh : 0 < h)
    (hg : ∀ x ∈ s, ∀ y ∈ t, 30*h ≤ torusDist x y) :
    Disjoint (ballOn s (5*h)) (ballOn t h) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,ha,hax⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨b,hb,hbx⟩ := (Finset.mem_filter.mp hy).2
  have ht := torus_triangle a x b
  rw [torus_symm x b] at ht
  have := hg a ha b hb
  omega

theorem gibbs_hs (H : Interaction e) (β : ℝ) : hs (G β (energy H)) = 1 := by
  let _ := config_ne e
  have h := (G_pd (energy_hermitian H) β).isHermitian
  rw [hs,hsSq,h.eq,G_sq (energy_hermitian H),trace_gibbs (energy_hermitian H)]
  simp

set_option maxHeartbeats 600000 in
theorem annulus_step (hβ : 0 < β) (hh : Sheet d₀ r J z H) (hh' : 0 < h)
    {s : Finset (Torus L)} (q : Annulus (ι := ι) (κ := κ) s (G β (energy H)) h
      (sweepConst d₀ r J z β) C c)
    (F : Tests e) {X : Alg e} (hx : HC X)
    (l : List (Finset (Torus L))) (hg : ∀ t ∈ l, t ≠ s → ∀ x ∈ s, ∀ y ∈ t, 30*h ≤ torusDist x y) :
    let W := G β (energy H)
    let A := (grad F W X)^(theta d₀ r J z β)
    let E := islandScale C c (volume L) h
    IslandStep W X (l.map (fun s => ballOn s h)) (ballOn s h)
      (islandGrad C (volume L) h*A+E) E := by
  let W := G β (energy H)
  let V := inFamily q.split (reduced q.a q.op)
  have hw := gibbs_hs H β
  obtain ⟨hv,hn⟩ := reduced_basis q.split q.ha q.gram
  have hst := reduced_stationary q.split q.ha q.hb q.hd ((rotate_hs q.unitary W).trans hw)
    q.pos q.restored q.upper q.lower
  obtain ⟨Y,hy,hS,hr⟩ := named_sweep hβ hh F hx q.origin q.size q.fits
  have hy' : Supported e (ballOn s (5*h))ᶜ Y := supported_mono (compl_le_compl q.covers) hS
  have hm (i) := (supported_prod _ _ _ _ hy' (supported_adjoint (q.place i))).2 disjoint_compl_left
  have ho (Z : Alg e) : Supported e (ballOn s h)ᶜ (onSheet q.approx V Z) := by
    obtain ⟨T,hT⟩ := reduced_avoids q.split q.ha q.op (rotate q.approx Z)
    rw [onSheet,show pull V _ = _ from hT]
    exact q.outside T
  refine ⟨onSheet q.approx V,fun _ => onSheet_HC _ hv,ho,?_,?_,?_⟩
  · intro Z t ht hZ
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    by_cases he : u = s
    · subst u; exact ho _
    exact sheet_preserves q.place (annulus_gap hh' (hg u hu he)) hZ
  · have he := sheet_moves hv q.rotateError hw (Real.sqrt_nonneg _) hst hx hy hn hr hm
    apply he.trans
    rw [add_assoc]
    refine add_le_add ?_ q.price
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right q.extent (Real.rpow_nonneg (grad_nonneg F W X) _)
  · intro Y hY
    exact (sheet_difference hv q.rotateError hw (Real.sqrt_nonneg _) hst hx hY).trans
      (add_le_add le_rfl ((le_add_of_nonneg_left (mul_nonneg (by norm_num) q.ha)).trans q.price))


end TwoD.B
