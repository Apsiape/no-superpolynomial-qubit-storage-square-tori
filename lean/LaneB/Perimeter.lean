import LaneB.PerRoot
import LaneB.EchoTail
import LaneJ.Inputs
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}

def fastTail (t : PerRates) (N : ℝ) (h : ℕ) :=
  t.A*N*Real.exp (-t.H*(h:ℝ))

def slowTail (t : PerRates) (N : ℝ) (h : ℕ) :=
  t.A*N*Real.exp (t.A*N-t.c*Real.exp (t.v*(h:ℝ)))

theorem per_lower (t : PerRates) (N : ℝ) (h : ℕ) (hn : 0 ≤ N)
    (hr : seriesRatio t N h ≤ 1/2) :
    fastTail t N h + slowTail t N h ≤ perCost t N h := by
  have h0 : 0 ≤ seriesRatio t N h := by unfold seriesRatio; positivity
  have h1 : 1 ≤ ∑' s : ℕ, (seriesRatio t N h)^s := by
    have he := summable_geometric_of_lt_one h0 (by linarith)
    simpa using he.le_tsum 0 (fun i _ => pow_nonneg h0 i)
  have := t.apos
  exact add_le_add (le_mul_of_one_le_right (by unfold fastTail; positivity) h1) le_rfl

structure PerLetters (t : PerRates) (h : ℕ) (D X : Alg e) : Prop where
  terms : ∃ (k : ℕ) (H : Alg e) (V : Fin k → Alg e) (s : Fin k → Finset (Torus L))
      (y T B q M ε Z : ℝ), H.IsHermitian ∧ |y| ≤ 1/2 ∧ 0 ≤ B ∧ 0 ≤ q ∧ ε ≤ M ∧
    ‖D⁻¹‖*‖D‖ ≤ Z ∧
    X = ∑ i, (cutIntegral y H (V i) - averageOut (s i)ᶜ (cutIntegral y H (V i))) ∧
    (∀ i, ProtectedRoots e D T B q M ε H (V i) (s i)) ∧
    Real.exp 1 * ((k:ℝ)*(B * (Real.sqrt (ε*M)*Real.exp 1) * nearMass y)) ≤ fastTail t (volume L) h ∧
    Real.exp 1 * (∑ i, Z * (2*‖V i‖) * perTailRate T * tailMass) ≤ slowTail t (volume L) h

theorem per_letters {t : PerRates} {D X : Alg e} (hp : PerLetters t h D X)
    (hr : seriesRatio t (volume L) h ≤ 1/2) :
    Real.exp 1 * ‖similarity D X‖ ≤ perCost t (volume L) h := by
  obtain ⟨k,H,V,s,y,T,B,q,M,ε,Z,hh,hy,hb,hq,hm,hz,rfl,hv,h₁,h₂⟩ := hp.terms
  rw [map_sum]
  have hi := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    root_perimeter hh hy hb hq hm hz (hv i)
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hi) (Real.exp_pos 1).le).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_add]
  exact (add_le_add h₁ h₂).trans (per_lower t _ h (by unfold TwoD.J.volume; positivity) hr)

theorem perimeter {t : PerRates} {A B : ℝ → Alg e} (ha : Continuous A) (hb : Continuous B)
    (hp : f.per = leftFlow B 1) (hd : f.trunc = leftFlow A 1)
    (hlocal : seriesRatio t (volume L) h ≤ 1/2 → perCost t (volume L) h ≤ 1 →
      ∀ s ∈ Set.Icc (0:ℝ) 1, PerLetters t h (leftFlow A s) (B s - A s)) :
    TwoD.J.Perimeter t h f := by
  refine ⟨hd.symm ▸ left_unit ha 1,?_⟩
  intro hr he
  let r := perCost t (volume L) h
  have ht (s) (hs : s ∈ Set.Icc (0:ℝ) 1) :
      Real.exp 1 * ‖relativeGen A B s‖ ≤ r := per_letters (hlocal hr he s hs) hr
  have hn : 0 ≤ r := (by positivity : 0 ≤ Real.exp 1 * ‖relativeGen A B 0‖).trans
    (ht 0 ⟨le_rfl, zero_le_one⟩)
  have hx : r / Real.exp 1 ≤ 1 :=
    (div_le_iff₀ (Real.exp_pos _)).mpr (by rw [one_mul]; exact he.trans (Real.one_le_exp (by norm_num)))
  have hu : 0 ≤ r / Real.exp 1 := by positivity
  have hf : ∀ s ∈ Set.uIcc (0:ℝ) 1, ‖relativeGen A B s‖ ≤ r / Real.exp 1 := by
    rw [Set.uIcc_of_le zero_le_one]
    intro s hs
    rw [le_div_iff₀ (Real.exp_pos _),mul_comm]
    exact ht s hs
  unfold perErr
  rw [hd,hp]
  change ‖rel (leftFlow A 1) (leftFlow B 1) - 1‖ ≤ r
  rw [relative_flow ha hb]
  apply (flow_minus_one hu hf).trans
  rw [abs_one,mul_one]
  exact (exp_small hu hx).trans_eq (mul_div_cancel₀ _ (Real.exp_pos _).ne')


end TwoD.B
