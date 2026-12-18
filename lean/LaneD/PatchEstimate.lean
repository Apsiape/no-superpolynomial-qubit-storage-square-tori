import LaneD.LocalAmplitude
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

theorem restore_norm {U F R : Op ι} (hu : U ∈ unitary _) (hi : F*R = 1) (X Y : Op ι) :
    hs (X - U*Y*F) ≤ hs (Uᴴ*X*R - Y)*‖F‖ := by
  have he : X - U*Y*F = U*(Uᴴ*X*R-Y)*F := by
    rw [mul_sub,sub_mul]
    simp only [mul_assoc]
    rw [← mul_assoc U Uᴴ,show U*Uᴴ = 1 from hu.2,one_mul,mul_eq_one_comm.mp hi,mul_one]
  rw [he]
  apply (hs_right _ _).trans
  rw [hs_unitary_left (⟨U,hu⟩ : Matrix.unitaryGroup ι ℂ)]

def localError (b : Bounds) (s : ℝ) (m k n l : ℕ) (C E : ℝ) :=
  halfPrice s (pairWall b s m) (frontPrice b s m k n) (fee b s m k n l*C*E^s)

/-- The state amplitude has a patch factor with an unrestricted exterior.
The exterior includes both indices of the spectator. -/
theorem patch_estimate [Nonempty κ] (hh : Sheet d₀ r J Z g) (hb : Bounded b β g) (hβ : 0 < β)
    (hc : CutSet g D a c) (hd : Divides (prune g a) P)
    (hn : n ≤ L) (hs : 0 < s) (hs' : s ≤ s₀ b) (hq : s ≤ 1/4) (hp : P ⊆ sq x n)
    (hr : Recovery b β conv s C) (hC : 0 < C)
    (F : Tests e) (hρ : ρ.PosDef) (ht : trace ρ = 1) :
    let G₀ := G 1 (cutBase β g a)
    let W := pairWall b s D.card
    let E := lineCost conv β (energy g) F ρ
    let ε := localError b s D.card ⌈r⌉₊ n (sq x n).card C E
    ∃ Y : Op (Config e × κ), Outside (d := e) P Y ∧ TwoD.hs (liftR κ G₀ * Y) ≤ W ∧
      TwoD.hs (powM ρ (1/2) - liftR κ (pairU β g a c) * (liftR κ G₀ * Y) *
        liftR κ (pairF β g a c)) ≤ W^2 * ε := by
  intro G₀ W E ε
  let _ := config_ne e
  let U := liftR κ (pairU β g a c)
  let B := liftR κ (pairF β g a c)
  let R := liftR κ (pairR β g a c)
  let ψ := powM ρ (1/2)
  let S := weave κ (siteSwap e P)
  let Y := Uᴴ * ψ * R
  have hD := pair_restore hb hc hs.le hs'
  have hu : U ∈ unitary _ := lift_unitary hD.unit
  have hF : B*R = 1 := by unfold B R;rw [← lift_mul,hD.inv,TwoD.B.lift_one]
  have hB : ‖B‖ ≤ W := (lift_norm _).trans hD.norm
  have hR : ‖R‖ ≤ W := (lift_norm _).trans hD.invnorm
  have hk : (cutBase β g a).IsHermitian := scaled_herm (energy_hermitian _) _
  have hg : trace (G₀ᴴ * G₀) = 1 := by
    unfold G₀
    rw [(G_pd hk 1).isHermitian.eq,G_sq hk,trace_gibbs hk]
  have hψ : TwoD.hs ψ = 1 := powM_mid_hs hρ ht (by simp)
  have hy : TwoD.hs Y ≤ W := by
    apply (hs_right _ _).trans
    rw [hs_unitary_left (⟨Uᴴ,unitary_star hu⟩ : Matrix.unitaryGroup _ ℂ),hψ,one_mul]
    exact hR
  have h1 := patch_half hh hb hβ hc hd hn hs hs' hq hp hr hC F hρ ht
  change TwoD.hs (err (big κ (β • energy g) (cutBase β g a)) (1/2) (ψ ⊗ₖ G₀)
    (up κ (pairU β g a c)*S*(up κ (pairU β g a c))ᴴ)) ≤ ε at h1
  have h2 := duplicate_restore (κ := κ) hD
  have h3 := undo_estimate h2.unit h2.inv (mid_move h2 (duplicate_comm (κ := κ) hd β)) (ψ ⊗ₖ G₀)
  have h4 : up κ (pairU β g a c)ᴴ * (ψ ⊗ₖ G₀) * up κ (pairR β g a c) = Y ⊗ₖ G₀ := by
    change (liftR κ (pairU β g a c)ᴴ ⊗ₖ (1:Alg e)) * (ψ ⊗ₖ G₀) * (R ⊗ₖ (1:Alg e)) = _
    rw [← mul_kronecker_mul,← mul_kronecker_mul,one_mul,mul_one,lift_adj]
  rw [← up_adj,h4] at h3
  rw [up_adj] at h3
  have hc' : TwoD.hs (bracket S (Y ⊗ₖ G₀)) ≤ ε * W :=
    by
      apply h3.trans
      exact mul_le_mul h1 ((up_norm _).trans hD.invnorm) (norm_nonneg _) ((hs_nn _).trans h1)
  obtain ⟨Z',hZ,hc''⟩ := after_swap hd β Y
  have ha := contract_bound hg Y S (weave_unitary (exchange_unitary _ _)) (weave_sq _ _)
  dsimp only at ha hc''
  change contractOut G₀ (S * (Y ⊗ₖ G₀) * S) = liftR κ G₀ * Z' at hc''
  rw [hc''] at ha
  refine ⟨Z',hZ,ha.1.trans hy,?_⟩
  apply (restore_norm hu hF ψ (liftR κ G₀ * Z')).trans
  exact (mul_le_mul (ha.2.trans hc') hB (norm_nonneg _) ((hs_nn _).trans (ha.2.trans hc'))).trans_eq
    (by ring)

end TwoD.D
