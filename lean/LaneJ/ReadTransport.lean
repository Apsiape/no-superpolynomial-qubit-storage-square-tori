import LaneJ.Read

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


structure PairOK (g : Mesh L n h) (hn : 100 ∣ n) (δ : ℝ) (ω X Y : Alg d) (b : Bool)
    (e : ℝ) (T U : Strategy d n) : Prop where
  fst : Good g hn δ ω X b e T
  snd : Good g hn δ ω Y b e U
  prod : Good g hn δ ω (X*Y) b e (T*U)

def reading (V : Display d g hn) (T U S R : Strategy d n) (p : Finset (GroupIdx n))
    (o : Option (GroupIdx n)) :=
  gap (V.state p) (showAt V p false o T) (showAt V p false o U)
    (showAt V p true o R) (showAt V p true o S)

theorem read_cost (h0 : Initial V δ ω) (step : ∀ p a, a ∉ p → ReplaceStep V p a)
    (hl : PairOK g hn δ ω X Y false e T U) (hr : PairOK g hn δ ω Y X true e S R)
    (hw : ω.PosSemidef) (hd : 0 ≤ δ) (hu : δ ≤ 1) (p : Finset (GroupIdx n)) (a) :
    |reading V T U S R p none - reading V T U S R p (some a)| ≤ 6*(2*e) := by
  apply gap_compare (staged h0 step p).1
  · exact ctl_cost h0 step hl.fst p a hw hd hu
  · exact ctl_cost h0 step hl.snd p a hw hd hu
  · exact ctl_cost h0 step hr.snd p a hw hd hu
  · exact ctl_cost h0 step hr.fst p a hw hd hu
  · rw [show_mul,show_mul]
    exact ctl_cost h0 step hl.prod p a hw hd hu
  · rw [show_mul,show_mul]
    exact ctl_cost h0 step hr.prod p a hw hd hu

theorem read_identical (hs : ReplaceStep V p a)
    (hl : PairOK g hn δ ω X Y false e T U) (hr : PairOK g hn δ ω Y X true e S R) :
    reading V T U S R (insert a p) (some a) = reading V T U S R p (some a) := by
  unfold reading gap
  rw [show_mul,show_mul,show_mul,show_mul]
  rw [forced_equal V hl.prod, forced_equal V hr.prod, forced_equal V hl.fst, forced_equal V hr.snd,
      forced_equal V hl.snd, forced_equal V hr.fst]
  rw [outside_rms hs (outside_sub (forced_outside V hl.prod a p) (forced_outside V hr.prod a p)),
      outside_rms hs (outside_sub (forced_outside V hl.fst a p) (forced_outside V hr.snd a p)),
      outside_rms hs (outside_sub (forced_outside V hl.snd a p) (forced_outside V hr.fst a p))]

theorem end_contraction (V : Display d g hn) (ht : Good g hn δ ω X b e T)
    (j : JointIdx n) : ‖showAt V .univ b none T j‖ ≤ 1 :=
  (NonUnitalStarAlgHom.norm_apply_le (V.put b .univ) _).trans (ht.bounded _)

theorem end_commutation (V : Display d g hn) (ht : Good g hn δ ω X false e T)
    (hs : Good g hn δ ω Y true e S) (j : JointIdx n) :
    Commute (showAt V .univ false none T j) (showAt V .univ true none S j) :=
  (supported_prod _ _ _ _
    (V.slots false .univ _ _ (ht.supp (plain hn .univ false j)))
    (V.slots true .univ _ _ (hs.supp (plain hn .univ true j)))).2 (final_disjoint ..)

theorem read_end (h0 : Initial V δ ω) (step : ∀ p a, a ∉ p → ReplaceStep V p a)
    (hl : PairOK g hn δ ω X Y false e T U) (hr : PairOK g hn δ ω Y X true e S R) :
    reading V T U S R .univ none ≤ 0 :=
  final_gap (staged h0 step _).1 (end_contraction V hl.fst) (end_contraction V hr.fst)
    (end_commutation V hl.fst hr.fst)

theorem start_control (V : Display d g hn) (X : Alg d) :
    control V ∅ true (fun _ => X) = control V ∅ false (fun _ => X) := by
  funext j
  simp only [control,V.start]

theorem rms_zero {R : Type} [Fintype R] (ρ : R → Op ι) : rms ρ 0 = 0 := by
  simp [rms,evalSq]

theorem gap_start (h0 : Initial V δ ω) (X Y : Alg d) :
    gap (V.state ∅) (control V ∅ false (fun _ => X)) (control V ∅ false (fun _ => Y))
      (control V ∅ true (fun _ => X)) (control V ∅ true (fun _ => Y)) =
    Real.sqrt (evalSq ω (bracket X Y)) := by
  rw [start_control V X,start_control V Y,gap,sub_self,sub_self,rms_zero,sub_zero,sub_zero,
    ctl_mul,ctl_mul,ctl_sub,start_rms h0]
  exact rms_const n δ ω (bracket X Y)

theorem read_start (h0 : Initial V δ ω)
    (hl : PairOK g hn δ ω X Y false e T U) (hr : PairOK g hn δ ω Y X true e S R) :
    Real.sqrt (evalSq ω (bracket X Y)) ≤ reading V T U S R ∅ none + 6*e := by
  have he := gap_compare h0.pos (ctl_start h0 hl.fst) (ctl_start h0 hl.snd)
    (ctl_start h0 hr.snd) (ctl_start h0 hr.fst)
    (by rw [show_mul,ctl_mul]; exact ctl_start h0 hl.prod)
    (by rw [show_mul,ctl_mul]; exact ctl_start h0 hr.prod)
  rw [gap_start h0] at he
  unfold reading
  linarith [(abs_le.mp he).1]

theorem block_sum {I : Type} [Fintype I] [DecidableEq I] (f : Finset I → ℝ)
    (cost : ∀ p i, i ∉ p → f p ≤ f (insert i p) + 24*e)
    (last : f .univ ≤ 0) : f ∅ ≤ Fintype.card I * (24*e) := by
  have h (p : Finset I) : f ∅ ≤ f p + p.card*(24*e) := by
    induction p using Finset.induction_on with
    | empty => simp
    | @insert a p ha ih =>
      rw [Finset.card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one]
      linarith [cost p a ha]
  have ht := h .univ
  rw [Finset.card_univ] at ht
  linarith

theorem read_transport (hv : Displays g hn δ ω)
    (hl : PairOK g hn δ ω X Y false e T U) (hr : PairOK g hn δ ω Y X true e S R)
    (hw : ω.PosSemidef) (hd : 0 ≤ δ) (hu : δ ≤ 1) :
    Real.sqrt (evalSq ω (bracket X Y)) ≤ 6*((1+4*(Fintype.card (GroupIdx n):ℝ))*e) := by
  obtain ⟨V,h0,step⟩ := hv
  have hh := read_cost h0 step hl hr hw hd hu
  have h := block_sum (e := e) (fun p => reading V T U S R p none) (by
    intro p a ha
    have hr' := hh (insert a p) a
    rw [read_identical (step p a ha) hl hr] at hr'
    linarith [(abs_le.mp hr').1,(abs_le.mp (hh p a)).2]) (read_end h0 step hl hr)
  linarith [read_start h0 hl hr]

end TwoD.J
