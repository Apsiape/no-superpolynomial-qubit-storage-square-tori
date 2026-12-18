import LaneD.SwapReturn
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

open Real
variable {L : ℕ} {e : Sites (Torus L)} {d₀ Z : ℕ} {r J β : ℝ} {g : Interaction e}
  {P : Finset (Torus L)} {a c : Fin g.count → Bool} {D : Finset (Fin g.count)}
  {x : Torus L} {n : ℕ} {s : ℝ} {b : Bounds} {F : Tests e} {conv : Convention}
  {ρ : Op (Config e × κ)} {C : ℝ}

def fee (b : Bounds) (s : ℝ) (m k n l : ℕ) :=
  let T := frontPrice b s m k n
  pathPrice (pairWall b s m) T (pairPrice b s m) (l * (T * (b.d₀:ℝ)^4))

theorem fee_nn (b : Bounds) (s : ℝ) (m k n l : ℕ) : 0 ≤ fee b s m k n l := by
  have := frontPrice_pos b s m k n
  have := pairWall_pos b s m
  have := pairPrice_nn b s m
  simp only [fee,pathPrice]; positivity

theorem patch_short [Nonempty κ] (hh : Sheet d₀ r J Z g) (hb : Bounded b β g) (hβ : 0 < β)
    (hc : CutSet g D a c) (hd : Divides (prune g a) P)
    (hn : n ≤ L) (hs : 0 ≤ s) (hs' : s ≤ s₀ b) (hp : P ⊆ sq x n)
    (hr : Recovery b β conv s C) (hC : 0 < C)
    (F : Tests e) (hρ : ρ.PosDef) (v : ℝ) :
    let K := cutBase β g a
    let H := big κ (β • energy g) K
    let S := weave κ (siteSwap e P)
    let U := up κ (pairU β g a c)
    let L₀ := lineCost conv β (energy g) F ρ
    let A := fee b s D.card ⌈r⌉₊ n (sq x n).card
    Tested (vertical s v) (powerError H (ρ ⊗ₖ gibbs 1 K) (U*S*Uᴴ) (vertical s v))
      (A * C * L₀^s * exp (decay*s*|v|)) := by
  intro K H S U L₀ A
  let _ := config_ne e
  have hk : K.IsHermitian := scaled_herm (energy_hermitian _) β
  have he := hr _ _ _ hb κ F ρ v
  have hM := mul_nonneg (mul_pos hC (exp_pos (decay*|v| * s))).le
    (Real.rpow_nonneg (lineCost_nn (energy_hermitian g) hβ conv F ρ) s)
  have hu := pair_tracked hb hβ (vertical_re s v) hs hs' hM he hc
  obtain ⟨hw,hm⟩ := sweep_track hh hb hc hd hn hs hs' hp (vertical_re s v) hM he
  have hD := pair_restore hb hc hs hs'
  have h := moving_swap (scaled_herm (energy_hermitian g) β) hk hD
    (pairWall_pos _ _ _) (frontPrice_pos _ _ _ _ _) (vertical_re s v) hu
    (weave_unitary (exchange_unitary e P)) hw hm
  rw [powerError,powM_tensor hρ (gibbs_pd hk 1)]
  apply tested_mono h
  unfold A fee pathPrice L₀
  exact le_of_eq (by ring_nf)

def halfPrice (s W T M : ℝ) :=
  2 * ((M * exp (1+(decay*s)^2)) ^ (1-share s (1/2+s)) *
      (exp 1 * (1+W*T*W)) ^ share s (1/2+s))

theorem patch_half [Nonempty κ] (hh : Sheet d₀ r J Z g) (hb : Bounded b β g) (hβ : 0 < β)
    (hc : CutSet g D a c) (hd : Divides (prune g a) P)
    (hn : n ≤ L) (hs : 0 < s) (hs' : s ≤ s₀ b) (hq : s ≤ 1/4) (hp : P ⊆ sq x n)
    (hr : Recovery b β conv s C) (hC : 0 < C)
    (F : Tests e) (hρ : ρ.PosDef) (ht : trace ρ = 1) :
    let K := cutBase β g a
    let H := big κ (β • energy g) K
    let S := weave κ (siteSwap e P)
    let U := up κ (pairU β g a c)
    let L₀ := lineCost conv β (energy g) F ρ
    let A := fee b s D.card ⌈r⌉₊ n (sq x n).card
    let W := pairWall b s D.card
    let T := frontPrice b s D.card ⌈r⌉₊ n
    TwoD.hs (err H (1/2) (powM ρ (1/2) ⊗ₖ G 1 K) (U*S*Uᴴ)) ≤ halfPrice s W T (A*C*L₀^s) := by
  intro K H S U L₀ A W T
  let _ := config_ne e
  have hk : K.IsHermitian := scaled_herm (energy_hermitian _) β
  have hH : H.IsHermitian := big_herm (scaled_herm (energy_hermitian g) β) hk
  have hD := duplicate_restore (κ := κ) (pair_restore hb hc hs.le hs')
  have hS : S ∈ unitary _ := weave_unitary (exchange_unitary _ _)
  have hu : U*S*Uᴴ ∈ unitary _ := Submonoid.mul_mem _
    (Submonoid.mul_mem _ hD.unit hS) (unitary_star hD.unit)
  have hτ : trace (ρ ⊗ₖ gibbs 1 K) = 1 := by rw [trace_kronecker,ht,trace_gibbs hk,one_mul]
  have hp' := gibbs_pd hk 1
  have hW : 0 < W := pairWall_pos _ _ _
  have hT : 0 < T := frontPrice_pos _ _ _ _ _
  have hL := lineCost_nn (energy_hermitian g) hβ conv F ρ
  have hf := front_bound (κ := κ) hh hb hc hd hn hs.le hs'
    (show Initial x n (sq x n) from ⟨Finset.Subset.refl _,fun _ _ _ hy _ => hy⟩)
  rw [Finset.inter_eq_right.mpr hp] at hf
  have hx := half_interpolate hH (duplicate_pd hρ hp') hτ (unitary_bound hu)
    hs (by linarith) (u := 1/2+s) (by linarith) (by linarith)
    (mul_nonneg (mul_nonneg (fee_nn _ _ _ _ _ _) hC.le) (Real.rpow_nonneg hL _))
    (mul_pos (mul_pos hW hT) hW)
    (patch_short hh hb hβ hc hd hn hs.le hs' hp hr hC F hρ)
    (far_bound hD (duplicate_comm hd β) hf)
  rw [powerError,powM_tensor hρ hp',powM_gibbs hk] at hx
  exact hx

end TwoD.D
