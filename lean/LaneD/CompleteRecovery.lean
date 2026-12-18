import LaneD.LocalChannel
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

variable {I : Type} [Fintype I] {u v : Finset S} {V : I → Alg d}

theorem partial_after_erasing {E : Channel (Config d) (Config d)}
    (he : ∀ X, adjAct E X = averageOut v X)
    (hf : ∀ X, Supported d vᶜ (pull V X)) (X : Alg d) :
    pushState V (E.act X) = pushState V X := by
  apply trace_pair_ext
  intro T
  rw [trace_mul_comm T,trace_mul_comm T,pull_dual,pull_dual,channel_dual,he,avg_fixed (hf T)]

theorem broad_push (V : I → Op ι) (X : Op (ι × κ)) :
    amplify (pushState V) X = pushState (fun i => liftR κ (V i)) X := by
  apply block_ext
  intro i j
  simp only [pushState,block_amplify,block_sum_aux,liftR,conjTranspose_kronecker,conjTranspose_one,block_right,block_left]

theorem broad_gains (V : I → Op ι) {X : Op (ι × κ)} (hx : 0 ≤ X) :
    amplify (pushState V) X ≤ amplify (pushState (completeK V)) X := by
  rw [broad_push,broad_push,pushState,pushState,Fintype.sum_option]
  simp only [completeK]
  exact le_add_of_nonneg_left (hx.posSemidef.mul_mul_conjTranspose_same _).nonneg

theorem amplify_exterior 
    {Z : Op (Config d × κ)} (hu : Outside (d := d) u Z)
    (hs : ∀ i, Supported d u (V i)) (X : Alg d) :
    amplify (pushState V) (amp Z (liftR κ X)) = amp Z (liftR κ (pushState V X)) := by
  rw [broad_push,pushState,pushState,amp,amp,liftR,liftR,kron_sum_left,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have hm : Commute (liftR κ (V i)) Z := hu _ (hs i)
  have ha := congrArg Matrix.conjTranspose hm.eq
  rw [conjTranspose_mul,conjTranspose_mul] at ha
  change _ = Z * liftR κ (_ * _ * _) * Zᴴ
  rw [lift_mul,lift_mul,lift_adj,← mul_assoc,← mul_assoc,hm.eq]
  simp only [liftR,mul_assoc] at ha ⊢
  rw [ha]

theorem complete_recovery (hu : pull V 1 ≤ 1) (hs : ∀ i, Supported d u (V i))
    (hf : ∀ X, Supported d vᶜ (pull V X)) :
    ∃ E : Channel (Config d) (Config d), Confined u E ∧ Uses vᶜ E ∧
      ∀ X : Op (Config d × κ), 0 ≤ X → amplify (pushState V) X ≤ amplify E.act X := by
  obtain ⟨A,ha⟩ := eraser d v
  obtain ⟨B,hb,hb'⟩ := of_pull _ (complete_tp hu)
  obtain ⟨C,hc,hc'⟩ := channel_links A B
  have hs' (i) : Supported d u (completeK V i) := by
    cases i with
    | none => exact defect_local hs
    | some i => exact hs i
  refine ⟨C,?_,uses_chain hc' (fun X => by rw [ha];exact avg_support _ _),?_⟩
  · intro t ht X hx
    rw [hc',ha,hb']
    exact shadow_support (confined_pull (fun i => supported_mono ht (hs' i)) hx) _
  intro X hx
  have hm : C.act = pushState (completeK V) ∘ A.act := funext fun Y => (hc Y).trans (hb _)
  have hm' : pushState V ∘ A.act = pushState V := funext (partial_after_erasing ha hf)
  rw [hm,← amplify_comp]
  have ht := broad_gains V (X := amplify A.act X) (by rw [wide_push]; exact push_pos _ hx)
  rwa [amplify_comp,hm'] at ht

end TwoD.D
