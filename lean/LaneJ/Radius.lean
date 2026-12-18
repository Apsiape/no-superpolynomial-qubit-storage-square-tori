import LaneJ.History
import LaneJ.Shells

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {S : Type} [Fintype S] [DecidableEq S] {a : Axes S} {d : Sites S}
variable {h r k i s j : ℕ} {e : Track} {w : Removal} {X Y : Alg d}
variable {A B C M N t : ℝ} {D : Drive d}
open Real
set_option maxHeartbeats 1700000
open Set
variable {V H : ℝ → Alg d} {rev : Bool} {g : ℕ → Finset S} {q : ℝ}


theorem minus_expanded (hx : Expanded d g q X M) : Expanded d g q (-X) M := by
  induction hx with
  | single j hs =>
    have he := sup_smul (-1) hs
    rw [neg_one_smul] at he
    simpa only [norm_neg] using Expanded.single (q := q) (s := g) j he
  | add _ _ ha hb => rw [neg_add]; exact .add ha hb
  | relax _ he ih => exact .relax ih he

theorem explicit_tail (hm : Monotone g) (hq : 0 ≤ q)
    (hx : Expanded d g q X M) (i : ℕ) :
    ‖X-keep d (g i) X‖ ≤ 2*M*exp (-q*(i:ℝ)) := by
  induction hx with
  | @single X j hs =>
    by_cases hi : j ≤ i
    · rw [keep_fixed (supported_mono (hm hi) hs),sub_self,norm_zero]
      positivity
    calc
      _ ≤ 2*‖X‖ := by linarith [norm_sub_le X (keep d (g i) X), keep_bound (g i) X]
      _ ≤ 2*‖X‖*exp (q*j+-q*i) := by
        apply le_mul_of_one_le_right (by positivity)
        rw [one_le_exp_iff]
        have hj : (i:ℝ) ≤ j := Nat.cast_le.mpr (by omega)
        nlinarith
      _ = _ := by rw [exp_add]; ring
  | add _ _ ha hb =>
    rw [map_add,add_sub_add_comm,mul_add,add_mul]
    exact (norm_add_le ..).trans (add_le_add ha hb)
  | relax _ he ih => exact ih.trans (by gcongr)

theorem all_sites (a : Axes S) (r : ℕ) :
    ∃ i, ∀ j, fourBalls a r j ⊆ fourBalls a r i := by
  let p (x : S) := a.R x + r + a.d x
  refine ⟨a.active.sup p, fun j x hx => ?_⟩
  have hm := (Finset.mem_filter.mp hx).1
  have hu : p x ≤ a.active.sup p := Finset.le_sup hm
  change a.R x + r + a.d x ≤ a.active.sup p at hu
  exact Finset.mem_filter.mpr ⟨hm,by omega,by omega,by omega⟩

theorem in_maximal {u : Finset S} (hu : ∀ j, g j ⊆ u)
    (hx : Expanded d g q X M) : Supported d u X := by
  induction hx with
  | single j hs => exact supported_mono (hu j) hs
  | add _ _ ha hb => exact sup_add ha hb
  | relax _ _ ih => exact ih

structure OdeBudget (a : Axes S) (r : ℕ) (H : ℝ → Alg d) (M N : ℝ) : Prop where
  mpos : 1 ≤ M
  npos : 0 ≤ N
  raw : ∀ t ∈ Icc (0:ℝ) 1, ‖H t‖ ≤ M
  caps : ∀ t ∈ Icc (0:ℝ) 1, Expanded d (fourBalls a r) 14 (H t) N

theorem negate_budget (hb : OdeBudget a r H M N) :
    OdeBudget a r (fun t => -H t) M N where
  mpos := hb.mpos
  npos := hb.npos
  raw t ht := by rw [norm_neg]; exact hb.raw t ht
  caps t ht := minus_expanded (hb.caps t ht)

theorem ode_saturates (hb : OdeBudget a r H M N) (hv : V 0 = 1)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt V (act rev (H t) (V t)) t) :
    ∃ j, Supported d (fourBalls a r j) (V 1) := by
  obtain ⟨i,hi⟩ := all_sites a r
  have he := ode_mark (s := fourBalls a r i) hv hd hb.raw hb.mpos
    (le_refl (0:ℝ)) fun t ht =>
      ⟨H t,in_maximal hi (hb.caps t ht),hb.raw t ht,by simp⟩
  simp only [mul_zero,zero_mul] at he
  have hh := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm he (norm_nonneg _)))
  refine ⟨i,?_⟩
  rw [hh]; exact keep_support ..

def extra (M N : ℝ) := 4*N*exp (2*M)

theorem ode_tails (hb : OdeBudget a r H M N) (hv : V 0 = 1)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt V (act rev (H t) (V t)) t) (i : ℕ) :
    ‖V 1-keep d (fourBalls a r i) (V 1)‖ ≤ extra M N*exp (-(12+2)*(i:ℝ)) := by
  have hn := hb.npos
  apply (ode_mark hv hd hb.raw hb.mpos (show 0 ≤ 2*N*exp (-14*(i:ℝ)) by positivity)
    (fun t ht => ⟨_,keep_support _ _,(keep_bound _ _).trans (hb.raw t ht),
      explicit_tail (mono_four a r) (by norm_num) (hb.caps t ht) i⟩)).trans_eq
  unfold extra
  ring_nf

def solutionFee (M N : ℝ) := exp M + 4*exp 12*extra M N

theorem full_series (hb : OdeBudget a r H M N) (hv : V 0 = 1)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt V (act rev (H t) (V t)) t) :
    Expanded d (fourBalls a r) 12 (V 1) (solutionFee M N) := by
  have hn := hb.npos
  have hc := ode_unweighted hv hd hb.raw (zero_le_one.trans hb.mpos) 1 ⟨zero_le_one,le_rfl⟩
  simpa only [Nat.cast_zero,mul_zero,exp_zero,one_mul,solutionFee] using
    from_shells (mono_four a r) (by norm_num : (0:ℝ) ≤ 12)
      (show 0 ≤ extra M N by unfold extra; positivity) hc 0 (fun i _ => ode_tails hb hv hd i)
      (ode_saturates hb hv hd)

theorem reduced_norm (hb : OdeBudget a r H 1 N) (hv : V 0 = 1)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt V (act rev (H t) (V t)) t) :
    ‖V 1-1‖ ≤ N*exp 1 := by
  refine ode_bound (V := fun t => V t-1) (W := fun t => act rev (H t) (V t))
    le_rfl hb.npos (by simp [hv]) (fun t ht => (hd t ht).sub_const _) ?_
  intro t ht
  have ht' := Ico_subset_Icc_self ht
  have h1 := hb.raw t ht'
  have h2 := expanded_norm (by norm_num) (hb.caps t ht')
  have h3 : ‖V t‖ ≤ ‖V t-1‖+1 := by
    simpa only [sub_add_cancel] using (norm_add_le (V t-1) 1).trans
      (add_le_add (le_refl _) (norm_one_le' _))
  apply (act_norm ..).trans
  calc
    _ ≤ ‖H t‖*(‖V t-1‖+1) := by gcongr
    _ ≤ _ := by rw [mul_add,mul_one]; gcongr

def rapidFee (N : ℝ) := N*exp 1 + 4*exp 12*extra 1 N

theorem reduced_series (hb : OdeBudget a r H 1 N) (hv : V 0 = 1)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt V (act rev (H t) (V t)) t) :
    Expanded d (fourBalls a r) 12 (V 1-1) (rapidFee N) := by
  have hn := hb.npos
  have hs : ∀ i : ℕ, ‖(V 1-1)-keep d (fourBalls a r i) (V 1-1)‖ ≤
      extra 1 N*exp (-(12+2)*(i:ℝ)) := by
    intro i
    rw [map_sub,keep_fixed (sup_one _ _),sub_sub_sub_cancel_right]
    exact ode_tails hb hv hd i
  obtain ⟨i,hi⟩ := ode_saturates hb hv hd
  simpa only [Nat.cast_zero,mul_zero,exp_zero,one_mul,rapidFee] using
    from_shells (mono_four a r) (by norm_num : (0:ℝ) ≤ 12)
      (show 0 ≤ extra 1 N by unfold extra; positivity) (reduced_norm hb hv hd)
      0 (fun i _ => hs i) ⟨i,sup_sub hi (sup_one _ _)⟩

end TwoD.J
