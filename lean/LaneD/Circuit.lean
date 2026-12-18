import LaneD.PairChannel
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

theorem trace_pair_ext {X Y : Op ι} (h : ∀ T, trace (T*X) = trace (T*Y)) : X = Y := by
  ext i j
  have ht := h (single j i 1)
  rw [trace_mul_comm,trace_mul_comm _ Y,trace_mul_single,trace_mul_single] at ht
  simpa using ht

theorem channel_links (E : Channel ι κ) (F : Channel κ τ) :
    ∃ C : Channel ι τ, (∀ X, C.act X = F.act (E.act X)) ∧
      ∀ Y, adjAct C Y = adjAct E (adjAct F Y) := by
  obtain ⟨C,hc⟩ := channel_comp E F
  refine ⟨C,fun X => congrFun hc X,fun Y => trace_pair_ext fun T => ?_⟩
  rw [← channel_dual,← channel_dual E,← channel_dual F,hc,Function.comp_apply]

theorem of_pull {I : Type} [Fintype I] (V : I → Matrix κ ι ℂ) (ht : pull V 1 = 1) :
    ∃ E : Channel ι κ, (∀ X, E.act X = pushState V X) ∧ (∀ X, adjAct E X = pull V X) := by
  let q := (Fintype.equivFin I).symm
  refine ⟨⟨_,fun j => V (q j),?_⟩,fun X => q.sum_comp (fun j => V j * X * (V j)ᴴ),
    fun X => q.sum_comp (fun j => (V j)ᴴ * X * V j)⟩
  rw [q.sum_comp (fun j => (V j)ᴴ * V j),← pull_one,ht]

theorem from_unitary {U : Op ι} (hu : U ∈ unitary (Op ι)) :
    ∃ E : Channel ι ι, (∀ X, E.act X = U*X*Uᴴ) ∧ (∀ X, adjAct E X = Uᴴ*X*U) := by
  obtain ⟨E,he,hf⟩ := of_pull (fun _ : Unit => U) (by simp only [pull_one,Fintype.sum_unique];exact hu.1)
  exact ⟨E,fun X => by simp [he,pushState],fun X => by simp [hf,pull]⟩

theorem eraser (d : Sites S) (s : Finset S) :
    ∃ E : Channel (Config d) (Config d), ∀ X, adjAct E X = averageOut s X := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨E,_,he⟩ := from_unitary (one_mem (unitary (Alg d)))
    exact ⟨E,fun X => by rw [he,conjTranspose_one,one_mul,mul_one,avg_empty]⟩
  | @insert x s hx ih =>
    obtain ⟨E,he⟩ := ih
    obtain ⟨F,_,hf⟩ := of_pull (twirlK d x) (by rw [← twirl_pull,twirl_one])
    obtain ⟨C,_,hc⟩ := channel_links F E
    exact ⟨C,fun X => by rw [hc,hf,he,avg_insert hx,twirl_pull]⟩

theorem within_two {X Y : Op ι} (hx : IsState X) (hy : IsState Y) : Within 2 X Y := by
  intro T ht
  rw [sub_mul,mass,trace_sub,Complex.sub_re]
  refine (abs_sub _ _).trans ((add_le_add (mass_mul_abs hx.1.nonneg ht)
    (mass_mul_abs hy.1.nonneg ht)).trans ?_)
  norm_num [mass,hx.2,hy.2]

end TwoD.D
