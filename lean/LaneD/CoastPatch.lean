import LaneD.CoastMask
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

def coastWidth (b : CoastParams) :=
  max (coastFit b.span) (2*coastCount b.span ⌈b.range⌉₊ b.degree)

theorem coast_size (p : Coast s b.span ⌈b.range⌉₊ h k) (hf : Sheet b.dim b.range J b.degree F)
    (hk : k ≤ h) :
    (cutIndices F p.right.inside ∪ cutIndices F p.left.inside).card ≤ coastWidth b*h := by
  have hc (v : CoastLine s b.span ⌈b.range⌉₊ k) :
      (cutIndices F v.inside).card ≤ coastCount b.span ⌈b.range⌉₊ b.degree*h := by
    refine (coast_indices hf p.ne le_rfl v.count).trans ?_
    rw [mul_right_comm]
    exact Nat.mul_le_mul_left _ hk
  apply (Finset.card_union_le ..).trans
  refine (Nat.add_le_add (hc p.right) (hc p.left)).trans ?_
  rw [← two_mul,← mul_assoc]
  exact Nat.mul_le_mul_right _ (le_max_right ..)

theorem coast_patch (p : Coast s b.span ⌈b.range⌉₊ h k) (hf : Sheet b.dim b.range J b.degree F)
    (hk : k ≤ h) (hh : 0 < h) (hi : TwoD.J.Island h b.span s) (hl : coastFit b.span*h ≤ L)
    (hr : (coastWidth b : ℝ) ≤ R) (hb : Bounded B β F) (hy : 0 ≤ y) (hy' : y ≤ s₀ B)
    (hp : GoodPatches R h α y B β F ρ) (hv : ρ.PosDef) (ht : trace ρ = 1)
    (hd : Real.exp (-α*h) < 1)
    (U : Matrix.unitaryGroup (Config e) ℂ)
    (hu : (U : Alg e) = leftFlow (genA (p.base (scaled F β))
      (energy (scaled F β) - p.base (scaled F β))) 1) :
    let D := zGram (rotate U (boltz (1/2) (energy (scaled F β))))
    ∃ Z : Op (Config e × τ), Outside (d := e) p.left.inside Z ∧ IsState (amp Z (liftR τ D)) ∧
      Within (4*Real.exp (-α*h)) (amp (liftR τ (U : Alg e))ᴴ ρ) (amp Z (liftR τ D)) := by
  obtain ⟨o,ho⟩ := coast_cover hi hh hl
  let a := maskTwo F p.right.inside p.left.inside
  have hc := both_cut F p.right.inside p.left.inside
  have hs := divided_two F p.right.inside p.left.inside
  have h₁ : p.left.inside ⊆ ballOn s (5*h) := ball_mono _ (by have := p.high;omega)
  have h₂ (m : ℕ) (hm : m ≤ coastWidth b*h) : (m:ℝ) ≤ R*h :=
    (show (m:ℝ) ≤ (coastWidth b:ℝ)*h by exact_mod_cast hm).trans (by gcongr)
  obtain ⟨Y,hY,_,he⟩ := hp _ _ _ _ o _ hc hs hl (h₁.trans ho)
    (h₂ _ (coast_size p hf hk)) (h₂ _ (Nat.mul_le_mul_right _ (le_max_left ..)))
  have hg : pairU β F a (allIn F) = U := by
    rw [one_restore,hu,scaled_energy]
    unfold a
    rw [both_energy]
    rfl
  obtain ⟨l,r,hm,h₃,h₄⟩ := hs.split_at
  have hx : cutBase β F a = β • energy (prune (prune F a) l) + β • energy (prune (prune F a) r) :=
    (congrArg (β • ·) hm).trans (smul_add ..)
  obtain ⟨Z,hz,hZ⟩ := exterior_extract hx (sup_smul _ h₃.energy_support) (sup_smul _ h₄.energy_support)
    ((energy_hermitian _).smul (show IsSelfAdjoint β by simp [IsSelfAdjoint])) hY
  have hf' := (pair_restore hb hc hy hy').factor
  dsimp only [a] at hg
  rw [hg,hZ] at he
  rw [hg,← scaled_energy] at hf'
  have ht' := representation U.property hf' (powM_mid_hs hv ht (by simp : ((1/2:ℂ)).re = 1/2)) hz he hd
  rw [(powM_half_pd ρ).isHermitian.eq,powM_sq hv] at ht'
  exact ht'

end TwoD.D
