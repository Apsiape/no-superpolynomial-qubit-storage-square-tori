import LaneJ.Barriers

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

open Real
set_option maxHeartbeats 1200000
variable {h r n : ℕ} {u v H : ℝ} {B : Op ι} {I : Type}


structure ClosedClass (P : Op ι → Prop) : Prop where
  empty : P 0
  add : ∀ {A B}, P A → P B → P (A+B)
  scale : ∀ {t : ℝ} {A}, 0 ≤ t → P A → P (t • A)

variable {P Q : Op ι → Prop} {b : I → Op ι} {r₀ : I → ℕ}

theorem class_sum (hp : ClosedClass P) {s : Finset I} {Z : I → Op ι}
    (hz : ∀ i ∈ s, P (Z i)) : P (∑ i ∈ s, Z i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using hp.empty
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hp.add (hz _ (Finset.mem_insert_self ..))
      (ih fun i hi => hz _ (Finset.mem_insert_of_mem hi))

structure Done (P Q : Op ι → Prop) (h r n : ℕ) (u v H : ℝ)
    (B E L F : Op ι) : Prop where
  early : P E
  late : Q L
  ep : 0 ≤ E
  lp : 0 ≤ L
  fp : 0 ≤ F
  total : E+L+F = B
  slow : L+F ≤ gate u h r • B
  loss : F ≤ discard v H n h r • B

def Finished (P Q : Op ι → Prop) (h r n : ℕ) (u v H : ℝ) (B : Op ι) :=
  ∃ E L F, Done P Q h r n u v H B E L F

structure Fork (b : I → Op ι) (r₀ : I → ℕ) (P Q : Op ι → Prop)
    (h : ℕ) (u v H : ℝ) (x : I) where
  m : ℕ
  child : ℕ → I
  mass : ℕ → ℝ
  jump : ℕ → ℕ
  win : Op ι
  live : 0 ≤ win
  early : r₀ x ≤ 60*h → P win
  late : 60*h < r₀ x → Q win
  cost : ∀ i, 0 ≤ mass i
  inc : ∀ i, 0 < jump i
  rad : ∀ i, r₀ (child i) = r₀ x + jump i
  total : win + ∑ i ∈ Finset.range (m+1), mass i • b (child i) = b x
  slow : r₀ x ≤ 60*h →
    ∑ i ∈ Finset.range (m+1), exp (u*(jump i:ℝ)) • (mass i • b (child i)) ≤ b x
  cross : r₀ x ≤ 60*h →
    ∑ i ∈ Finset.range (m+1), exp (v*(jump i:ℝ)) • (mass i • b (child i)) ≤ H • b x
  fast : 60*h < r₀ x →
    ∑ i ∈ Finset.range (m+1), exp (v*(jump i:ℝ)) • (mass i • b (child i)) ≤ b x

theorem finish_stopped (hp : ClosedClass P) (hq : ClosedClass Q)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 0 ≤ B) (hr : 66*h < r) :
    Finished P Q h r n u v H B := by
  have he := gate_ge hu (by omega : 60*h ≤ r)
  have hf := raw_ge hv hr.le
  refine ⟨0,0,B,hp.empty,hq.empty,le_rfl,le_rfl,hb,by simp,?_,?_⟩
  · rw [zero_add]
    simpa only [one_smul] using scale_m he hb
  · rw [discard,ite_eq_right (by omega : ¬r ≤ 60*h)]
    simpa only [one_smul] using scale_m hf hb

theorem finish_fork (hp : ClosedClass P) (hq : ClosedClass Q)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hH : 0 ≤ H) (hb : ∀ x, 0 ≤ b x)
    {x : I} (t : Fork b r₀ P Q h u v H x)
    (ih : ∀ i, Finished P Q h (r₀ (t.child i)) n u v H (b (t.child i))) :
    Finished P Q h (r₀ x) (n+1) u v H (b x) := by
  choose E L F he using ih
  let s := Finset.range (t.m+1)
  let addUp (M : ℕ → Op ι) := ∑ i ∈ s, t.mass i • M i
  let D (i : ℕ) := t.mass i • b (t.child i)
  have hd (i : ℕ) (_ : i ∈ s) : 0 ≤ D i := pos_m (t.cost i) (hb _)
  have hc : ∑ i ∈ s, D i ≤ b x := le_trans (le_add_of_nonneg_left t.live) t.total.le
  have join (M : ℕ → Op ι) (hm : ∀ i, 0 ≤ M i) : 0 ≤ addUp M :=
    Finset.sum_nonneg fun i _ => pos_m (t.cost i) (hm i)
  have ep := join E fun i => (he i).ep
  have lp := join L fun i => (he i).lp
  have fp := join F fun i => (he i).fp
  have ewin : P (addUp E) := class_sum hp fun i _ => hp.scale (t.cost i) (he i).early
  have lwin : Q (addUp L) := class_sum hq fun i _ => hq.scale (t.cost i) (he i).late
  have total : t.win + (addUp E + addUp L + addUp F) = b x := by
    apply Eq.trans _ t.total
    simp only [addUp,← Finset.sum_add_distrib,← smul_add,fun i => (he i).total,s]
  have loss : addUp F ≤ ∑ i ∈ s, discard v H n h (r₀ x+t.jump i) • D i := by
    apply Finset.sum_le_sum
    intro i _
    dsimp only [D]
    rw [← t.rad,smul_comm (discard _ _ _ _ _) (t.mass i)]
    exact mono_m (t.cost i) (he i).loss
  rcases le_or_gt (r₀ x) (60*h) with hr | hr
  · refine ⟨t.win+addUp E,addUp L,addUp F,hp.add (t.early hr) ewin,lwin,
      add_nonneg t.live ep,lp,fp,by simpa only [add_assoc] using total,?_,
      loss.trans (early_bound (hb _) hH hv hd hc (t.cross hr) hr n)⟩
    dsimp only [addUp]
    rw [← Finset.sum_add_distrib]
    refine le_trans (Finset.sum_le_sum ?_) (gate_bound (t.slow hr) (r₀ x) h)
    intro i _
    rw [← smul_add,← t.rad,smul_comm (gate _ _ _) (t.mass i)]
    exact mono_m (t.cost i) (he i).slow
  · have ht : addUp E + (t.win + addUp L) + addUp F = b x := by rw [← total]; abel
    refine ⟨addUp E,t.win+addUp L,addUp F,ewin,hq.add (t.late hr) lwin,
      ep,add_nonneg t.live lp,fp,ht,?_,loss.trans (late_bound (t.fast hr) hr n H)⟩
    rw [add_assoc] at ht
    have hg := scale_m (gate_ge hu hr.le) (hb x)
    rw [one_smul] at hg
    exact le_trans (le_add_of_nonneg_left ep) (ht.le.trans hg)

theorem stopped_tree (hp : ClosedClass P) (hq : ClosedClass Q)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hH : 0 ≤ H) (hb : ∀ x, 0 ≤ b x)
    (step : ∀ x, r₀ x ≤ 66*h → Nonempty (Fork b r₀ P Q h u v H x)) (x : I)
    (hn : 66*h < r₀ x+n) : Finished P Q h (r₀ x) n u v H (b x) := by
  induction n generalizing x with
  | zero => exact finish_stopped hp hq hu hv (hb x) hn
  | succ n ih =>
    by_cases hr : r₀ x ≤ 66*h
    · obtain ⟨t⟩ := step x hr
      refine finish_fork hp hq hu hv hH hb t fun i => ih _ ?_
      rw [t.rad]
      have := t.inc i
      omega
    · exact finish_stopped hp hq hu hv (hb x) (lt_of_not_ge hr)

end TwoD.J
