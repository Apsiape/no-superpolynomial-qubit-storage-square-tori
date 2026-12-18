import LaneJ.ReadTransport

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {L n h : ℕ} {g : Mesh L n h} {hn : 100 ∣ n} {d : Sites (Torus L)}
set_option maxHeartbeats 800000
variable {V : Display d g hn} {p : Finset (GroupIdx n)} {a : GroupIdx n}
    {ω : Alg d} {δ : ℝ} {b : Bool} {r : RecordVec n}
variable {X Y : Alg d} {T U S R : Strategy d n} {e : ℝ}
variable {W : Alg d} {N E ε : ℝ}

def Avoid (h : ℕ) (W X : Alg d) (E : ℝ) :=
  ∀ s, Pattern h islandCap s → ∃ A, HC A ∧ Supported d sᶜ A ∧ rightNorm W (A-X) ≤ E

structure Budget (g : Mesh L n h) (W ω : Alg d) (δ ε N E : ℝ) : Prop where
  size : 0 < h
  count : (Fintype.card (GroupIdx n):ℝ) ≤ N
  wn : ω.PosSemidef
  mass_one : mass ω = 1
  comp : traceTest ω (W*Wᴴ) ε
  err : 0 ≤ ε
  basic : Real.sqrt ε ≤ E
  d0 : 0 ≤ δ
  d1 : δ ≤ 1
  exceptional : Real.sqrt (N*δ) ≤ E

theorem choose_read (g : Mesh L n h) (b : Bool) (hX : Avoid h W X E) :
    ∃ T : Strategy d n, (∀ l, HC (T l)) ∧ (∀ l, Supported d (survives g b l) (T l)) ∧
      ∀ l, Pattern h islandCap (erased g b l) → rightNorm W (T l-X) ≤ E := by
  have he (l : Finset (Torus n)) : ∃ A, HC A ∧ Supported d (survives g b l) A ∧
      (Pattern h islandCap (erased g b l) → rightNorm W (A-X) ≤ E) := by
    by_cases hs : Pattern h islandCap (erased g b l)
    · obtain ⟨A,ha,hb,hc⟩ := hX _ hs
      exact ⟨A,ha,hb,fun _ => hc⟩
    · exact ⟨0,⟨Matrix.isHermitian_zero, by simp⟩,sup_zero ..,fun hp => (hs hp).elim⟩
  choose T ht hu hv using he
  exact ⟨T,ht,hu,hv⟩

theorem safe_pattern (g : Mesh L n h) (hn : 100 ∣ n) (hh : 0 < h) (b : Bool)
    (p : Finset (GroupIdx n)) (o : Option (GroupIdx n)) (hr : ¬flaggedAny r) :
    Pattern h islandCap (erased g b (maskLoss hn o (patternAt hn p r))) := by
  have he := good_patterns (hn := hn) g hh b (p := p) (r := r) (fun i _ he => hr ⟨i,he⟩)
  cases o with
  | none => exact he.1
  | some a => exact he.2 a

theorem good_read (hn : 100 ∣ n) (q : Budget g W ω δ ε N E) (hx : ‖X‖ ≤ 1)
    (ht : ∀ l, ‖T l‖ ≤ 1) (hs : ∀ l, Supported d (survives g b l) (T l))
    (he : ∀ l, Pattern h islandCap (erased g b l) → rightNorm W (T l-X) ≤ 6*E) :
    Good g hn δ ω X b (12*E) T := by
  have he0 : 0 ≤ E := (Real.sqrt_nonneg _).trans q.basic
  refine ⟨ht,hs,?_⟩
  intro p o
  have hp : 0 ≤ N := le_trans (by positivity) q.count
  have hr := whole_cost q.d0 q.d1 q.count
  apply le_trans _ (show 8*E + 2*Real.sqrt (N*δ) ≤ 12*E by linarith [q.exceptional])
  refine mixture_error (fun r => law_nonneg q.d0 q.d1 r) (law_sum n δ) flaggedAny
    (by positivity) (mul_nonneg hp q.d0) hr ?_ ?_
  · intro i hi
    let l := maskLoss hn o (patternAt hn p i)
    have h1 := he l (safe_pattern g hn q.size b p o hi)
    have h2 := (trace_transfer q.err q.wn q.comp (diff_bound (ht l) hx)).1
    unfold rightNorm at h1
    exact h2.trans (pow_le_pow_left₀ (add_nonneg (hs_nn _) (by positivity))
      (by linarith [q.basic]) 2)
  · intro i; exact unit_cost q.wn q.mass_one (diff_bound (ht _) hx)

theorem prepare_pair (hn : 100 ∣ n) (b : Bool) (q : Budget g W ω δ ε N E)
    (hx : HC X) (hy : HC Y) (dx : defect W X ≤ E) (dy : defect W Y ≤ E)
    (ax : Avoid h W X E) (ay : Avoid h W Y E) :
    ∃ T U, PairOK g hn δ ω X Y b (12*E) T U := by
  obtain ⟨T,ht,ts,te⟩ := choose_read g b ax
  obtain ⟨U,hu,us,ue⟩ := choose_read g b ay
  have he0 := (Real.sqrt_nonneg _).trans q.basic
  refine ⟨T,U, good_read hn q hx.2 (fun _ => (ht _).2) ts
      (fun l hl => (te l hl).trans (by linarith)),
    good_read hn q hy.2 (fun _ => (hu _).2) us (fun l hl => (ue l hl).trans (by linarith)),
    good_read hn q (mul_bound hx.2 hy.2) (fun i => mul_bound (ht i).2 (hu i).2)
      (fun i => sup_mul (ts i) (us i)) ?_⟩
  intro i hi
  exact (four_near hx hy (ht i) (hu i) (te i hi) (ue i hi)).2.2.1.trans (by linarith)

theorem to_original (hv : Displays g hn δ ω) (q : Budget g W ω δ ε N E)
    (hx : HC X) (hy : HC Y) (dx : defect W X ≤ E) (dy : defect W Y ≤ E)
    (ax : Avoid h W X E) (ay : Avoid h W Y E) :
    rightNorm W (bracket X Y) ≤ 6*((1+4*N)*(12*E)) + 2*E := by
  obtain ⟨T,U,hl⟩ := prepare_pair hn false q hx hy dx dy ax ay
  obtain ⟨S,R,hr⟩ := prepare_pair hn true q hy hx dy dx ay ax
  have h1 := read_transport hv hl hr q.wn q.d0 q.d1
  have he := (Real.sqrt_nonneg _).trans q.basic
  have h2 := (trace_transfer q.err q.wn q.comp
    (diff_bound (mul_bound hx.2 hy.2) (mul_bound hy.2 hx.2))).2
  unfold bracket at h1 ⊢
  nlinarith only [h1,h2,q.basic,mul_le_mul_of_nonneg_right q.count he]

end TwoD.J
