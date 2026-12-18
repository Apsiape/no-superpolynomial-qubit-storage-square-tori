import LaneJ.Probability
import LaneJ.Project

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


theorem wider (g : Mesh L n h) (hn : 100 ∣ n) (a : GroupIdx n) (p : Finset (GroupIdx n))
    (r : RecordVec n) (b : Bool) :
    survives g b (patternAt hn (insert a p) r) ⊆ survives g b (patternAt hn p r) := by
  intro x hx
  rw [survives, patternAt, Finset.biUnion_insert] at hx
  rw [survives, patternAt, Finset.mem_compl]
  refine fun he => Finset.mem_compl.mp hx (Finset.mem_union.mpr ?_)
  rcases Finset.mem_union.mp he with h | h
  · exact .inl h
  obtain ⟨y,hy,hx⟩ := Finset.mem_biUnion.mp h
  exact .inr (Finset.mem_biUnion.mpr ⟨y, Finset.mem_union.mpr (.inr hy), hx⟩)

theorem staged (h0 : Initial V δ ω) (step : ∀ p a, a ∉ p → ReplaceStep V p a)
    (p : Finset (GroupIdx n)) :
    (∀ j, (V.state p j).PosSemidef) ∧
    ∀ b r Z, Supported d (survives g b (patternAt hn p r)) Z →
      selected V p b r Z = law δ r * quad ω Z := by
  induction p using Finset.induction_on with
  | empty => exact ⟨h0.pos,fun b r Z _ => h0.test b r Z⟩
  | @insert a p ha ih =>
    have t := step p a ha
    exact ⟨t.pos,fun b r Z hz => (t.marginal b r Z hz).trans
      (ih.2 b r Z (supported_mono (wider ..) hz))⟩

def control (V : Display d g hn) (p : Finset (GroupIdx n)) (b : Bool)
    (T : RecordVec n → Alg d) (j : JointIdx n) :=
  V.put b p (T (readSide b j))

theorem ctl_sub (V : Display d g hn) (p : Finset (GroupIdx n)) (b : Bool)
    (T U : RecordVec n → Alg d) :
    control V p b T - control V p b U = control V p b (T-U) := by
  ext1 j
  simp only [Pi.sub_apply,control,map_sub]

theorem ctl_mul (V : Display d g hn) (p : Finset (GroupIdx n)) (b : Bool)
    (T U : RecordVec n → Alg d) :
    control V p b T * control V p b U = control V p b (T*U) := by
  ext1 j
  simp only [Pi.mul_apply,control,map_mul]

def idealLaw (n : ℕ) (δ : ℝ) (ω : Alg d) (r : RecordVec n) := law δ r • ω

theorem rms_select (V : Display d g hn) (p : Finset (GroupIdx n)) (b : Bool)
    (T : RecordVec n → Alg d) (he : ∀ r, selected V p b r (T r) = law δ r * quad ω (T r)) :
    rms (V.state p) (control V p b T) = rms (idealLaw n δ ω) T := by
  have hl (r) : evalSq (idealLaw n δ ω r) (T r) = selected V p b r (T r) := by
    rw [he,evalSq,idealLaw,smul_mul_assoc,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
    rfl
  rw [rms,rms]
  simp_rw [hl]
  rw [Fintype.sum_prod_type]
  cases b
  · rfl
  · rw [Finset.sum_comm]; rfl

theorem rms_const (n : ℕ) (δ : ℝ) (ω T : Alg d) :
    rms (idealLaw n δ ω) (fun _ => T) = Real.sqrt (evalSq ω T) := by
  have he (r) : evalSq (idealLaw n δ ω r) T = law δ r * evalSq ω T := by
    rw [evalSq,idealLaw,smul_mul_assoc,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
    rfl
  simp only [rms,he,← Finset.sum_mul,law_sum,one_mul]

theorem start_rms (h0 : Initial V δ ω) (b : Bool) (T : RecordVec n → Alg d) :
    rms (V.state ∅) (control V ∅ b T) = rms (idealLaw n δ ω) T :=
  rms_select _ _ _ _ (fun _ => h0.test ..)

def uses (g : Mesh L n h) (hn : 100 ∣ n) (b : Bool) (p : Finset (GroupIdx n))
    (T : RecordVec n → Alg d) :=
  ∀ r, Supported d (survives g b (patternAt hn p r)) (T r)

theorem mid_rms (h0 : Initial V δ ω) (step : ∀ p a, a ∉ p → ReplaceStep V p a)
    {T : RecordVec n → Alg d} (ht : uses g hn b p T) :
    rms (V.state p) (control V p b T) = rms (idealLaw n δ ω) T :=
  rms_select _ _ _ _ (fun i => (staged h0 step p).2 b i _ (ht i))

theorem uses_mul {T U : RecordVec n → Alg d} (ht : uses g hn b p T)
    (hu : uses g hn b p U) : uses g hn b p (T*U) :=
  fun r => sup_mul (ht r) (hu r)

theorem uses_sub {T U : RecordVec n → Alg d} (ht : uses g hn b p T)
    (hu : uses g hn b p U) : uses g hn b p (T-U) :=
  fun r => sup_sub (ht r) (hu r)

end TwoD.J
