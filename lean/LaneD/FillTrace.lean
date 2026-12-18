import LaneD.RefRotation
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

variable {U : Matrix.unitaryGroup (Config e) ℂ} {δ ε : ℝ} {ω : Op (Config e × τ)}

theorem erase_cost {M C : Channel (Config d) (Config d)} {u : Finset S}
    (h : ∀ X, adjAct C X = averageOut u (adjAct M X)) {X : Op (Config d × κ)}
    (hx : IsState X) {a : ℝ}
    (he : ∀ T : Op (Config d × κ), HC T →
      ‖amplify (adjAct M) T - amplify (averageOut u) (amplify (adjAct M) T)‖ ≤ a) :
    Within a (amplify C.act X) (amplify M.act X) := by
  intro T ht
  have ht' : adjAct C = averageOut u ∘ adjAct M := funext h
  rw [mass,sub_mul,trace_sub,amplify_dual (channel_dual C),
    amplify_dual (channel_dual M),ht',← amplify_comp,← trace_sub,← mul_sub]
  exact (state_test_bound hx _).trans ((norm_sub_rev _ _).le.trans (he T ht))

theorem rotate_lift_ref (U : Matrix.unitaryGroup ι ℂ) {D : Channel ι ι}
    (h : ∀ X, adjAct D X = (U : Op ι)ᴴ * X * U) (T : Op (ι × κ)) :
    amplify (adjAct D) T = rotate (wideU κ U) T := by
  apply block_ext
  intro i j
  rw [block_amplify,h,rotate,Unitary.conjStarAlgAut_star_apply]
  change _ = block ((liftR κ (U : Op ι))ᴴ * T * liftR κ (U : Op ι)) i j
  rw [← lift_adj]
  simp only [liftR,block_right,block_left]


theorem fill_error (hu : rotatingTests U h δ)
    (hd : ∀ x, e.dim x ≤ d₀) (hδ : 0 ≤ δ)
    {E : Channel (Config e) (Config e)} (he : ∀ x ∈ s, Uses (ballOn {x} h)ᶜ E)
    (hw : IsState ω) :
    ∃ C : Channel (Config e) (Config e), Uses sᶜ C ∧
      Within (TwoD.J.volume L * ((d₀:ℝ)^2 * (2*δ))) (amplify C.act ω)
        (amplify E.act (turnRef (U : Alg e) ω)) := by
  obtain ⟨A,ha⟩ := eraser e s
  obtain ⟨D,hd₁,hd₂⟩ := turn_channel (κ := τ) U.property
  obtain ⟨M,hm,hm'⟩ := channel_links D E
  obtain ⟨C,hc,hc'⟩ := channel_links A M
  refine ⟨C,uses_chain hc' (fun X => by rw [ha];exact avg_support _ _),?_⟩
  have h₁ : M.act = E.act ∘ D.act := funext hm
  have heq : amplify M.act ω = amplify E.act (turnRef (U : Alg e) ω) := by
    rw [h₁,← amplify_comp,hd₁]
  rw [← heq]
  refine erase_cost (C := C) (M := M) (u := s) (fun X => (hc' X).trans (ha _)) hw ?_
  intro T ht
  let Z := amplify (adjAct E) T
  have hs (x) (hx : x ∈ s) : OnSites (ballOn {x} h)ᶜ Z := fun i j => he x hx (block T i j)
  have hey := rotated_fill hu (wide_hc E ht) hs hd hδ
  have hm₀ : adjAct M = adjAct D ∘ adjAct E := funext hm'
  rw [hm₀,← amplify_comp,rotate_lift_ref U hd₂]
  exact hey

theorem patterns_repair (hu : rotatingTests U h δ)
    (hd : ∀ x, e.dim x ≤ d₀) (hδ : 0 ≤ δ) (ht : PatternMaps h TwoD.J.islandCap α ρ)
    (hw : IsState ω) (hp : Within ε (turnRef (U : Alg e)ᴴ ρ) ω) :
    Repairs h (TwoD.J.volume L * ((d₀:ℝ)^2 * (2*δ)) + (ε + TwoD.J.volume L * α)) ω ρ := by
  intro s hs
  obtain ⟨E,he,hf⟩ := ht _ hs
  obtain ⟨C,hc,hC⟩ := fill_error hu hd hδ he hw
  have hh := turn_within U.property (within_symm hp)
  rw [turn_cancel U.property] at hh
  exact ⟨C,hc,within_add hC (within_add (wide_contract E hh) hf)⟩

end TwoD.D
