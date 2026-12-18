import LaneD.ConjugateChannel
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

variable {τ : Type} [Fintype τ] [DecidableEq τ]
variable {L h k n m d₀ z : ℕ} {e : Sites (Torus L)} {s : Finset (Torus L)}
  {r J β : ℝ} {F : Interaction e}
variable {b : CoastParams} {p : Coast s b.span ⌈b.range⌉₊ h k}
  {q : Config e ≃ (ι × κ)} {P Y : Op ι} {W : Op (ι × κ)}

variable {w R α y : ℝ} {B : Bounds} {ρ : Op (Config e × τ)}

theorem fixes_transfer {X Y : Op (ι × κ)} {a d : ℝ} {E : Channel ι ι} (h : Fixes a X E)
    (hd : Within d Y X) : Fixes (d+a+d) Y E :=
  within_add (within_add (wide_contract E hd) h) (within_symm hd)

set_option maxHeartbeats 480000 in
theorem back_channel {U : Alg d} {Y : Op (Config d × κ)} {s t : Finset S}
    {E : Channel (Config d) (Config d)} (hu : U ∈ unitary _)
    (hs : Supported d s U) (ht : Supported d t U) (hc : Confined s E)
    (hf : Uses t E) (he : Fixes α (turnRef Uᴴ Y) E) :
    ∃ C : Channel (Config d) (Config d), Confined s C ∧ Uses t C ∧ Fixes α Y C := by
  obtain ⟨A,hA,hA'⟩ := turn_channel (κ := κ) (unitary_star hu)
  obtain ⟨B,hB,hB'⟩ := turn_channel (κ := κ) hu
  obtain ⟨D,hD,hD'⟩ := channel_links E B
  obtain ⟨C,hC,hC'⟩ := channel_links A D
  refine ⟨C,?_,?_,?_⟩
  · intro u h X hx
    have hv := supported_mono h hs
    rw [hC',hD',hA',hB',conjTranspose_conjTranspose]
    exact sup_mul (sup_mul hv (hc u h _ (sup_mul (sup_mul (sup_star hv) hx) hv))) (sup_star hv)
  · intro X
    rw [hC',hD',hA',conjTranspose_conjTranspose]
    exact sup_mul (sup_mul ht (hf _)) (sup_star ht)
  have h₁ : C.act = B.act ∘ E.act ∘ A.act := funext fun X => (hC X).trans (hD _)
  rw [Fixes,h₁,← amplify_comp,← amplify_comp,hA,hB]
  have hf' := turn_within hu he
  rw [turn_cancel hu] at hf'
  exact hf'

def IslandMap (h : ℕ) (s : Finset (Torus L)) (α : ℝ) (ρ : Op (Config e × τ)) :=
  ∃ E : Channel (Config e) (Config e), Confined (ballOn s (5*h)) E ∧
    Uses (ballOn s h)ᶜ E ∧ Fixes α ρ E

theorem island_map (p : Coast s b.span ⌈b.range⌉₊ h k)
    (hf : Sheet b.dim b.range J b.degree F) (hF : b.valid (scaled F β))
    (hk : k ≤ h) (hh : 0 < h) (hi : TwoD.J.Island h b.span s) (hl : coastFit b.span*h ≤ L)
    (hr : (coastWidth b : ℝ) ≤ R) (hb : Bounded B β F) (hy : 0 ≤ y) (hy' : y ≤ s₀ B)
    (hp : GoodPatches R h α y B β F ρ) (hv : ρ.PosDef) (ht : trace ρ = 1)
    (hd : Real.exp (-α*h) < 1) {c : ℝ} (u : RimBudget b c k) :
    IslandMap h s (8*Real.exp (-α*h) + 5*b.price c k) ρ := by
  obtain ⟨i,j,q,hj,hq⟩ := finite_factors e p.right.insideᶜ
  let _ : Nonempty (Fin j) := hj
  obtain ⟨v,hv'⟩ := named_restore hF p u.range u.small (by linarith [u.near])
  obtain ⟨Z,hz,hZ,hD⟩ := coast_patch p hf hk hh hi hl hr hb hy hy' hp hv ht hd _ hv'
  obtain ⟨E,he,he',hf'⟩ := recover_exterior hq u hF v hz hZ
  have hh' := turn_distance v.full.property v.approx.property v.error
    (κ := τ) (ρ := ρ) ⟨hv.posSemidef,ht⟩
  rw [turn_adj] at hh'
  have hm := fixes_transfer hf' (within_add (within_symm hh') hD)
  exact back_channel v.approx.property (supported_mono Finset.inter_subset_left v.supp)
    (supported_mono Finset.inter_subset_right v.supp) he he'
    (within_mono hm (by linarith [(coast_charge u).2,b.err_nn k]))

end TwoD.D
