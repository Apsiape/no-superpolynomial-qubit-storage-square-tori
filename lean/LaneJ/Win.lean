import LaneJ.Ratios
import LaneJ.Contact
import LaneJ.SplitU

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {L n h k r : ℕ} {g : Mesh L n h} {d : Sites (Torus L)} {i : Torus n}
    {f : Frame d n} {b : Bool} {G₀ F P : Alg d} {A B H δ : ℝ}
    {T : Trial d} {m : Auxiliary d}
open Real
set_option maxHeartbeats 1800000

def historyRate (A B : ℝ) := 2*(2*growth (rateCost A B))+4

structure Prepared (h k : ℕ) (A B δ : ℝ) : Prop where
  large : 100 ≤ k
  thin : 10*k ≤ h
  cost : rateCost A B ≤ k
  positive : 0 ≤ A
  scale : 1 ≤ B
  err : 0 ≤ δ
  small : localErr δ k ≤ 1/8
  stop : viable (historyRate A B) h k

theorem local_err_nn (hd : 0 ≤ δ) (k : ℕ) : 0 ≤ localErr δ k := by
  unfold localErr fastErr; positivity

theorem rate_nonneg (ha : 0 ≤ A) (hb : 1 ≤ B) : 0 ≤ 2*growth (rateCost A B) := by
  have := large_rate ha hb
  rw [growth]; linarith

theorem win_test (h₀ : Prepared h k A B δ) (hh : RangeOK h r k) (hf : IsUnit F)
    (hs : LocalData g f i b r k A B H δ G₀ F T m)
    (hp : Trail d (chart g f i) k (54*h) P r) :
    let Z := posSquare (branch h r T P)
    (r ≤ 60*h → SingleOutput g f i b G₀ Z (1-6*localErr δ k) (1+6*localErr δ k)) ∧
    (60*h < r → SingleOutput g f i b G₀ Z 0 (lateCharge A B k)) := by
  obtain ⟨hlists,heqs⟩ := paired_equations h₀.positive hf hs.sector hs.retained hs.filters hs.split
  have hm := placed (trial_layout _ hh) hlists hp
  have ht := contact_C2 hp hs.sector.fr hs.collar
  obtain ⟨hl,hu⟩ := trail_cost hp
  push_cast at hl hu
  obtain ⟨v,M,hv,hM,hB,hU⟩ := hs.traced P hp (trail_unit hp) hl hu hm ht
  have cj := hs.bands v M hB hU
  have cd := hs.correct v M hB cj
  have hc := compare_both hh h₀.positive h₀.scale h₀.cost hf hs.sector hlists heqs hs.axes hp
  have hd : δ ≤ localErr δ k := by unfold localErr fastErr; exact le_add_of_nonneg_left (by positivity)
  constructor
  · intro hr
    exact early_out hB.pos hv (from_first_marginal hh h₀.positive h₀.scale h₀.err hB.pos hM hc hr)
      (correct_extend cd hB.pos hd) (local_err_nn h₀.err k) h₀.small
  · intro hr
    exact late_out hB.pos hv (from_second_marginal hh h₀.positive h₀.scale hB.pos hM hc hr)
      cd (hd.trans h₀.small)

def totalErr (A B : ℝ) (h k : ℕ) (δ : ℝ) :=
  6*localErr δ k + exp (-√h) + lateCharge A B k*exp (-√h)

theorem trial_family (h₀ : Prepared h k A B δ) (hf : IsUnit F)
    (hw : f.patch i = G₀*(F*Fᴴ)*G₀ᴴ)
    (T : ℕ → Trial d)
    (ht : ∀ r, RangeOK h r k → ∃ m, LocalData g f i b r k A B H δ G₀ F (T r) m) :
    ∃ X, Protects g f i b (67*exp (-(1/8000)*(h:ℝ))) (totalErr A B h k δ) X := by
  have hg : ∀ r P, Trail d (chart g f i) k (54*h) P r → r ≤ 66*h → RangeOK h r k :=
    fun _ _ hp hr => ⟨h₀.large,h₀.thin,trail_order hp,hr⟩
  have hc := rate_nonneg h₀.positive h₀.scale
  have he : 0 ≤ historyRate A B := by unfold historyRate; linarith
  have hr (x : Twig d (chart g f i) h k) (hx : x.R ≤ 66*h) :
      TrialReady (opened (chart g f i) x.R k) (relTrial F T x) (historyRate A B) k (x.R ≤ 60*h) := by
    have hh := hg _ _ x.hist hx
    obtain ⟨m,hm⟩ := ht x.R hh
    obtain ⟨hL,hE⟩ := paired_equations h₀.positive hf hm.sector hm.retained hm.filters hm.split
    exact history_ready hf hc (by have := h₀.large; omega) x
      (at_trial hh h₀.positive h₀.scale h₀.cost hf hm.sector hL hE)
  obtain ⟨E,Y,R,hp⟩ := run_tree hf h₀.stop he hr
  refine protect_totals (η := 6*localErr δ k) (ρ := lateCharge A B k)
    (mul_nonneg (by norm_num) (local_err_nn h₀.err k)) (by unfold lateCharge; positivity)
    hw hp (out_pool ?_ hp.first) (out_pool ?_ hp.second)
  · intro r P hP hr hs
    have hh := hg _ _ hP hr
    obtain ⟨m,hm⟩ := ht _ hh
    have hl : r ≤ 60*h := by simpa using hs.symm
    exact (win_test h₀ hh hf hm hP).1 hl
  · intro r P hP hr hs
    have hh := hg _ _ hP hr
    obtain ⟨m,hm⟩ := ht _ hh
    have hl : 60*h < r := by simpa using hs.symm
    exact (win_test h₀ hh hf hm hP).2 hl

theorem both_orientations (h₀ : Prepared h k A B δ) (ht : LocalCuts g f k A B H δ) :
    Oriented g f (67*exp (-(1/8000)*(h:ℝ))) (totalErr A B h k δ) := by
  intro i b
  obtain ⟨G₀,F,hf,hw,hb⟩ := ht i
  obtain ⟨T,hT⟩ := hb b
  exact trial_family h₀ hf hw T (fun r hh => hT r hh.lo hh.hi (trial_layout _ hh))

end TwoD.J
