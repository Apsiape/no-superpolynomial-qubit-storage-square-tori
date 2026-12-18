import LaneJ.Slots
import LaneJ.Stages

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

abbrev Strategy (d : Sites (Torus L)) (n : ℕ) := Finset (Torus n) → Alg d

variable {X Y : Alg d} {T U : Strategy d n} {e : ℝ}

def maskLoss (hn : 100 ∣ n) (o : Option (GroupIdx n)) (l : Finset (Torus n)) :=
  match o with
  | none => l
  | some a => fullLoss hn a l

def lookup (hn : 100 ∣ n) (p : Finset (GroupIdx n)) (o : Option (GroupIdx n))
    (T : Strategy d n) (r : RecordVec n) := T (maskLoss hn o (patternAt hn p r))

def showAt (V : Display d g hn) (p : Finset (GroupIdx n)) (b : Bool)
    (o : Option (GroupIdx n)) (T : Strategy d n) := control V p b (lookup hn p o T)

structure Good (g : Mesh L n h) (hn : 100 ∣ n) (δ : ℝ) (ω X : Alg d) (b : Bool)
    (e : ℝ) (T : Strategy d n) : Prop where
  bounded : ∀ l, ‖T l‖ ≤ 1
  supp : ∀ l, Supported d (survives g b l) (T l)
  accuracy : ∀ p o, rms (idealLaw n δ ω) (lookup hn p o T - fun _ => X) ≤ e



theorem show_mul (V : Display d g hn) (p : Finset (GroupIdx n)) (b : Bool)
    (o : Option (GroupIdx n)) (T U : Strategy d n) :
    showAt V p b o T * showAt V p b o U = showAt V p b o (T*U) := by
  rw [showAt,showAt,ctl_mul]; rfl

theorem mask_uses (ht : Good g hn δ ω X b e T) (p : Finset (GroupIdx n)) (o) :
    uses g hn b p (lookup hn p o T) := by
  intro r
  cases o with
  | none => exact ht.supp _
  | some a =>
    apply supported_mono _ (ht.supp (fullLoss hn a (patternAt hn p r)))
    intro x hx
    rw [survives,fullLoss,holes_join] at hx
    simp only [survives,Finset.mem_compl,Finset.mem_union,not_or] at hx ⊢
    exact ⟨hx.1,hx.2.1⟩

theorem ctl_cost (h0 : Initial V δ ω) (step : ∀ p a, a ∉ p → ReplaceStep V p a)
    (ht : Good g hn δ ω X b e T) (p : Finset (GroupIdx n)) (a : GroupIdx n)
    (hw : ω.PosSemidef) (hd : 0 ≤ δ) (hu : δ ≤ 1) :
    rms (V.state p) (showAt V p b none T - showAt V p b (some a) T) ≤ 2*e := by
  have hp (r : RecordVec n) : (idealLaw n δ ω r).PosSemidef := hw.smul (law_nonneg hd hu r)
  let C : RecordVec n → Alg d := fun _ => X
  let P := lookup hn p none T
  let Q := lookup hn p (some a) T
  rw [showAt,showAt,ctl_sub,mid_rms h0 step (uses_sub (mask_uses ht _ _) (mask_uses ht _ _))]
  rw [show P-Q = P-C+(C-Q) by abel]
  apply (rms_add hp _ _).trans
  rw [rms_flip hp C Q,two_mul]
  exact add_le_add (ht.accuracy p none) (ht.accuracy p (some a))

theorem ctl_start (h0 : Initial V δ ω) (ht : Good g hn δ ω X b e T) :
    rms (V.state ∅) (showAt V ∅ b none T - control V ∅ b (fun _ => X)) ≤ e := by
  rw [showAt,ctl_sub,start_rms h0]
  exact ht.accuracy .. 

theorem forced_equal (V : Display d g hn) (ht : Good g hn δ ω X b e T)
    (a : GroupIdx n) (p : Finset (GroupIdx n)) :
    showAt V (insert a p) b (some a) T = showAt V p b (some a) T := by
  funext j
  simp only [showAt,control,lookup,maskLoss,forced_insert]
  apply V.external
  apply supported_mono _ (ht.supp _)
  exact fun _ hx => Finset.mem_compl.mpr (omit_region hx)

def Outside (d : Sites (Torus L)) (g : Mesh L n h) (hn : 100 ∣ n) (a : GroupIdx n)
    (T : JointIdx n → Alg (doubled d)) :=
  insensitive a T ∧ ∀ j, Supported (doubled d) (layers (region g hn a))ᶜ (T j)

theorem forced_outside (V : Display d g hn) (ht : Good g hn δ ω X b e T)
    (a : GroupIdx n) (p : Finset (GroupIdx n)) :
    Outside d g hn a (showAt V p b (some a) T) := by
  constructor
  · intro j j' he
    simp only [showAt,control,lookup,maskLoss]
    rw [forced_indep hn p a _ _ (he b)]
  · intro j
    apply supported_mono _ (V.slots b p _ _
      (ht.supp (fullLoss hn a (patternAt hn p (readSide b j)))))
    intro x hx
    exact Finset.mem_compl.mpr (Finset.disjoint_left.mp (forced_out g hn b p a _) hx)

theorem outside_sub {Z Z' : JointIdx n → Alg (doubled d)}
    (ht : Outside d g hn a Z) (hu : Outside d g hn a Z') : Outside d g hn a (Z-Z') :=
  ⟨fun j k he => by simp only [Pi.sub_apply, ht.1 j k he, hu.1 j k he],
    fun j => sup_sub (ht.2 _) (hu.2 _)⟩

theorem outside_rms (hs : ReplaceStep V p a)
    {Z : JointIdx n → Alg (doubled d)} (ht : Outside d g hn a Z) :
    rms (V.state p) Z = rms (V.state (insert a p)) Z :=
  congrArg Real.sqrt (hs.outside _ ht.1 ht.2)

end TwoD.J
