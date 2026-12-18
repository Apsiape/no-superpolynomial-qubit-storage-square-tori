import LaneA.Cone
import Mathlib.Analysis.InnerProductSpace.Calculus
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.A
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000


theorem matrix_sum_units (X : Op ι) : ∑ i, ∑ j, X i j • single i j (1:ℂ) = X := by
  ext; simp [Matrix.sum_apply,single_apply,ite_and]

theorem matrix_deriv {f : ℝ → Op ι} {V : Op ι} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun u => f u i j) (V i j) t) : HasDerivAt f V t := by
  have H := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (h i j).smul_const (single i j (1:ℂ))
  simpa only [matrix_sum_units] using H

theorem matrix_cont {f : ℝ → Op ι} {s : Set ℝ}
    (h : ∀ i j, ContinuousOn (fun u => f u i j) s) : ContinuousOn f s := by
  have hh : ContinuousOn (fun u => ∑ i, ∑ j, f u i j • single i j (1:ℂ)) s :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (h i j).smul continuousOn_const
  simpa only [matrix_sum_units] using hh

theorem entry_cont {f : ℝ → Op ι} {s : Set ℝ}
    (h : ContinuousOn f s) (i j : ι) : ContinuousOn (fun u => f u i j) s := by
  have H : ContinuousOn (fun u => trace (f u * single j i (1:ℂ))) s :=
    (traceAt (single j i (1:ℂ))).continuous.comp_continuousOn h
  simpa [trace_mul_single] using H

theorem amp_positive {L T : Path ι} (h : Evolution L T) (hm : ∀ t ≥ 0, Markov (L t))
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (B : Op (ι × κ))
    (ρ : κ → κ → Op ι) (hρ : ∀ a b, T u (ρ a b) = block B a b)
    (hB : B.PosSemidef) :
    (Matrix.of fun i j : ι × κ => T v (ρ i.2 j.2) i.1 j.1).PosSemidef := by
  let f (z : ℝ) : Op (ι × κ) := Matrix.of fun i j => T z (ρ i.2 j.2) i.1 j.1
  obtain ⟨bad,hd⟩ := h.2.2.2 (v+1) (by linarith)
  refine cone_invariance L hu huv h.2.2.1 hm f bad ?_ ?_ ?_
  · exact matrix_cont fun i j =>
      (entry_cont (h.2.1 (ρ i.2 j.2)) i.1 j.1).mono fun _ ht => hu.trans ht.1
  · intro t ht hreg
    have he := (hd t ⟨hu.trans_lt ht.1,by linarith [ht.2]⟩ hreg).2
    choose V hV hv using fun a b => trace_deriv_strong (he (ρ a b))
    refine ⟨Matrix.of fun i j => V i.2 j.2 i.1 j.1,
      matrix_deriv fun i j => ?_, fun a b => hv a b⟩
    have hentry := trace_deriv (hV i.2 j.2) (single j.1 i.1 1)
    simpa [f,trace_mul_single] using hentry
  · have he : f u = B := by ext; simp [f,hρ,block]
    rwa [he]

theorem constant_pieces {f : ℝ → ℂ} {u v : ℝ} (huv : u ≤ v) (bad : Finset ℝ)
    (hc : ContinuousOn f (Icc u v))
    (hd : ∀ t ∈ Ioo u v, t ∉ bad → HasDerivAt f 0 t) : f v = f u := by
  have h : -(‖f u - f u‖^2) ≤ -(‖f v - f u‖^2) := by
    apply mono_pieces (f := fun z => -(‖f z - f u‖^2)) huv bad (by fun_prop)
    intro t ht hreg
    refine ⟨_,((hd t ht hreg).sub_const (f u)).norm_sq.neg,?_⟩
    simp
  simpa [sub_eq_zero] using h

theorem trace_preserved {L T : Path ι} (h : Evolution L T) (hm : ∀ t ≥ 0, Markov (L t))
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (ρ : Op ι) : trace (T v ρ) = trace (T u ρ) := by
  obtain ⟨bad,hd⟩ := h.2.2.2 (v+1) (by linarith)
  refine constant_pieces (f := fun z => trace (T z ρ)) huv bad ?_ ?_
  · have hh : ContinuousOn (fun z => trace (T z ρ * 1)) (Ici 0) :=
      (traceAt (1 : Op ι)).continuous.comp_continuousOn (h.2.1 ρ)
    simpa only [mul_one] using hh.mono (show Icc u v ⊆ Ici 0 from fun _ ht => hu.trans ht.1)
  · intro t ht hreg
    have he := (hd t ⟨hu.trans_lt ht.1,by linarith [ht.2]⟩ hreg).2 ρ 1
    simpa [markov_unital (hm t (hu.trans ht.1.le))] using he

/-- CPTP divisibility for the given nonautonomous evolution. -/
theorem positive (L T : Path ι) (h : Evolution L T) (hm : ∀ t ≥ 0, Markov (L t))
    (u : ℝ) (hu : 0 ≤ u) (v : ℝ) (huv : u ≤ v) :
    ∃ R : Channel ι ι, T v = R.act ∘ T u := by
  obtain ⟨e,he⟩ := flow_equiv h hu
  obtain ⟨d,hd⟩ := flow_equiv h (hu.trans huv)
  let Q := (e.symm.trans d).toLinearMap
  have hQ (X : Op ι) : Q X = T v (e.symm X) := by rw [hd]; rfl
  have htp (X : Op ι) : trace (Q X) = trace X := by
    rw [hQ,trace_preserved h hm hu huv,he,e.apply_symm_apply]
  have hcp (n : ℕ) (X : Op (ι × Fin n)) (hX : X.PosSemidef) : (amplify Q X).PosSemidef := by
    simp only [amplify,hQ]
    exact amp_positive h hm hu huv X (fun a b => e.symm (block X a b))
      (by intros; rw [he,e.apply_symm_apply]) hX
  obtain ⟨R,hR⟩ := kraus Q hcp htp
  refine ⟨R,?_⟩
  funext X
  rw [hR,Function.comp_apply,hQ,he,e.symm_apply_apply]

theorem forward_channel {L T : Path ι} (h : Evolution L T) (hm : ∀ t ≥ 0, Markov (L t))
    {t : ℝ} (ht : 0 ≤ t) : ∃ R : Channel ι ι, T t = R.act := by
  simpa [h.1] using positive L T h hm 0 le_rfl t ht

end TwoD.A

