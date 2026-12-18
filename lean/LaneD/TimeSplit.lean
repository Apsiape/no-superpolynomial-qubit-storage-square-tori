import LaneD.SplitRate
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.B TwoD.X
open TwoD.J (Mesh vertex volume)
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {F : Interaction e}
variable {d₀ z : ℕ} {r J β C q y : ℝ}

open TwoD.A Real
variable {τ : Type} [Fintype τ] [DecidableEq τ]
variable {δ ε : ℝ} {X Y : Op (ι × κ)}

theorem CanSplit.map (hp : CanSplit δ X) (Q : Channel ι τ) :
    CanSplit δ (amplify Q.act X) := by
  obtain ⟨W,hw,hh⟩ := hp
  obtain ⟨M,hm⟩ := paired_channel (fun _ => Q)
  refine ⟨_,wide_state M hw,fun b T ht => ?_⟩
  have he : amplify (adjAct M) (readLeg b T) = readLeg b (amplify (adjAct Q) T) := by
    apply block_ext
    intro i j
    simp only [readLeg,block_amplify,hm]
  rw [amplify_dual (channel_dual M),he,amplify_dual (channel_dual Q)]
  exact hh b _ (wide_hc Q ht)

theorem CanSplit.transport {η : ℝ} (hp : CanSplit δ X) (h : Within ε X Y) (he : δ+ε ≤ η) :
    CanSplit η Y := by
  obtain ⟨W,hw,hh⟩ := hp
  refine ⟨W,hw,fun b T ht => le_trans ?_ he⟩
  have h1 := h T ht
  rw [mass,sub_mul,trace_sub,Complex.sub_re] at h1
  exact (abs_sub_le _ _ _).trans (add_le_add (hh b T ht) h1)

def BranchInterval (N : ℕ) (ε : ℝ) (P : Propagator ι) (a v : ℝ) :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] [Nonempty κ],
    Fintype.card κ ≤ 2^N → ∀ X : Op (ι × κ), IsState X →
      ∃ t ∈ Ioo a v, CanSplit ε (amplify (P t a) X)

theorem branch_interval {B : Bounds} {R γ a v : ℝ} {k : ℕ} {P : Propagator (Config e)}
    (hp : PatchInterval R h 6 B β F P a v) (hs : Sheet d₀ r J z F) (hb : Bounded B β F)
    (hr : SplitReady B d₀ r J z β R γ k h) (hl : k*h ≤ L) (hv : volume L ≤ exp h)
    (he : splitCost d₀ r J z β γ L h + 2*regWeight (Torus L) ≤ ε) :
    BranchInterval (L^2) ε P a v := by
  intro κ _ _ _ hd X hx
  obtain ⟨t,U,ρ,ht,hu,hρ,htr,hy,hg⟩ := hp κ hd X hx
  have hspl := hr hl hv hs hb hρ htr hg
  obtain ⟨Q,hq,_⟩ := turn_channel (κ := κ) (U := Uᴴ) (by
    exact ⟨by rw [Matrix.star_eq_conjTranspose,conjTranspose_conjTranspose];exact hu.2,
      by rw [Matrix.star_eq_conjTranspose,conjTranspose_conjTranspose];exact hu.1⟩)
  have hm := hspl.map Q
  rw [hq] at hm
  exact ⟨t,ht,hm.transport hy he⟩

end TwoD.D
